//! Test expressions run on the host, never in the deployed contract.
//! Compare XDR values, not object handles (even two equal strings can have
//! different handles). Each test has a separate ledger and mock registry.
mod addresses;
mod binding;
mod eval;
use addresses::*;
use binding::{Binding, Layout};
#[cfg(feature = "meter-harness")]
pub mod harness;
pub mod resources;
mod trace;
pub mod verification;
use crate::{
    Source,
    ir::Type,
    syntax::{self, Expr, test_helpers::helper},
};
use sha2::{Digest, Sha256};
use soroban_env_host::{
    AddressObject, ContractFunctionSet, Env, EnvBase, Host, HostError, Symbol, TryFromVal, Val,
    events::HostEvent, xdr::*,
};
use std::{
    cell::{Cell, RefCell},
    collections::{BTreeMap, VecDeque},
    path::Path,
    rc::Rc,
};

type Result<T> = std::result::Result<T, String>;
pub fn err(e: impl std::fmt::Debug) -> String {
    format!("{e:?}")
}

const MAX_DEPENDENCY_BYTES: u64 = 8 * 1024 * 1024;
pub const XDR_LIMITS: Limits = Limits {
    depth: 500,
    len: 32 * 1024 * 1024,
};

fn dependency_root(root: &Path) -> &Path {
    let marker = |path: &Path| {
        path.join("soro.build.json").is_file()
            || path.join("Cargo.toml").is_file()
            || path.join(".git").exists()
    };
    root.ancestors().find(|path| marker(path)).unwrap_or(root)
}

fn dependency_path(root: &Path, name: &str) -> Result<std::path::PathBuf> {
    let relative = Path::new(name);
    if name.is_empty()
        || relative.is_absolute()
        || relative.components().any(|part| {
            !matches!(
                part,
                std::path::Component::Normal(_)
                    | std::path::Component::CurDir
                    | std::path::Component::ParentDir
            )
        })
    {
        return Err(format!("invalid dependency path {name:?}"));
    }
    // The parent of a bare `main.soro` is the empty path, meaning `.`.
    let base = root.join(".").canonicalize().map_err(err)?;
    let project = dependency_root(&base);
    let candidate = base.join(relative);
    let metadata = std::fs::symlink_metadata(&candidate).map_err(err)?;
    if metadata.file_type().is_symlink() {
        return Err(format!("dependency {name:?} must not be a symlink"));
    }
    if !metadata.is_file() {
        return Err(format!("dependency {name:?} is not a regular file"));
    }
    if metadata.len() > MAX_DEPENDENCY_BYTES {
        return Err(format!(
            "dependency {name:?} exceeds {MAX_DEPENDENCY_BYTES} bytes"
        ));
    }
    let path = candidate.canonicalize().map_err(err)?;
    if !path.starts_with(project) {
        return Err(format!(
            "dependency {name:?} escapes project root {}",
            project.display()
        ));
    }
    Ok(path)
}

fn read_dependency(path: &Path) -> Result<String> {
    use std::io::Read;
    let file = std::fs::File::open(path).map_err(err)?;
    let mut bytes = Vec::new();
    file.take(MAX_DEPENDENCY_BYTES + 1)
        .read_to_end(&mut bytes)
        .map_err(err)?;
    if bytes.len() as u64 > MAX_DEPENDENCY_BYTES {
        return Err(format!(
            "dependency {} exceeds {MAX_DEPENDENCY_BYTES} bytes",
            path.display()
        ));
    }
    String::from_utf8(bytes).map_err(|e| e.to_string())
}
fn scalar_type(value: &ScVal) -> Option<Type> {
    use ScVal::*;
    Some(match value {
        U32(_) => Type::U32,
        I32(_) => Type::I32,
        U64(_) => Type::U64,
        I64(_) => Type::I64,
        U128(_) => Type::U128,
        I128(_) => Type::I128,
        U256(_) => Type::U256,
        I256(_) => Type::I256,
        Bool(_) => Type::Bool,
        Address(ScAddress::Account(_) | ScAddress::Contract(_)) => Type::Address,
        Address(ScAddress::MuxedAccount(_) | ScAddress::MuxedContract(_)) => Type::MuxedAddress,
        Address(_) => return None,
        Symbol(_) => Type::Symbol,
        Bytes(_) => Type::Bytes,
        String(_) => Type::String,
        Void => Type::Unit,
        _ => return None,
    })
}
fn named_field<'a, T>(fields: &'a [(String, T)], key: &ScVal) -> Option<&'a T> {
    let ScVal::Symbol(s) = key else { return None };
    fields
        .iter()
        .find(|(name, _)| name.as_bytes() == s.0.as_slice())
        .map(|(_, t)| t)
}

fn canonical_map(entries: &[ScMapEntry]) -> bool {
    entries.windows(2).all(|w| w[0].key < w[1].key)
}

// Tuples start at zero. A union or enum stores its tag before the payload.
fn sequence_fields<'a>(
    c: &'a crate::ir::Contract,
    ty: &'a Type,
    items: &[ScVal],
) -> Option<(usize, &'a [Type])> {
    if let Type::Tuple(fields) = ty {
        return Some((0, fields));
    }
    let name = ty.name()?;
    match c.schemas.get(name) {
        Some(syntax::Schema::Tuple(fields)) => Some((0, fields)),
        Some(syntax::Schema::Union(cases)) => Some((1, named_field(cases, items.first()?)?)),
        _ if let Some(ScVal::Symbol(tag)) = items.first()
            && c.enums.get(name)?.contains(&tag.to_utf8_string_lossy()) =>
        {
            Some((1, &[]))
        }
        _ => None,
    }
}

// Tests can construct raw XDR. Check the actual shape, including every
// element, rather than trusting the name of the constructor or helper.
fn matches_type(c: &crate::ir::Contract, v: &ScVal, ty: &Type) -> bool {
    match (ty, v) {
        (Type::Fixed(n), ScVal::Bytes(b)) => b.len() == *n as usize,
        (Type::Optional(inner), _) => *v == ScVal::Void || matches_type(c, v, inner),
        // Raw XDR can contain unsorted or duplicate keys. Only canonical
        // maps can cross a typed map or record boundary.
        (Type::Map(..) | Type::Named(_), ScVal::Map(Some(items))) if !canonical_map(items) => false,
        (Type::Vector(inner), ScVal::Vec(Some(items))) => {
            items.iter().all(|v| matches_type(c, v, inner))
        }
        (Type::Map(k, t), ScVal::Map(Some(items))) => items
            .iter()
            .all(|e| matches_type(c, &e.key, k) && matches_type(c, &e.val, t)),
        (Type::Tuple(_) | Type::Named(_), ScVal::Vec(Some(items))) => sequence_fields(c, ty, items)
            .is_some_and(|(start, fields)| {
                items.len() == start + fields.len()
                    && items[start..]
                        .iter()
                        .zip(fields)
                        .all(|(v, t)| matches_type(c, v, t))
            }),
        (Type::Val, _)
        | (
            Type::MuxedAddress,
            ScVal::Address(
                ScAddress::Account(_)
                | ScAddress::Contract(_)
                | ScAddress::MuxedAccount(_)
                | ScAddress::MuxedContract(_),
            ),
        ) => true,

        (Type::Named(name), ScVal::Map(Some(items))) => c.records.get(name).is_some_and(|fields| {
            if c.exact_record(name) {
                fields.len() == items.len()
                    && fields.iter().all(|(name, t)| {
                        items.iter().any(|e| {
                            matches!(&e.key, ScVal::Symbol(s) if s.0.as_slice()==name.as_bytes())
                                && matches_type(c, &e.val, t)
                        })
                    })
            } else {
                items.iter().all(|e| matches!(&e.key, ScVal::Symbol(_)))
                    && fields.iter().all(|(name, t)| {
                        match items.iter().find(|e| {
                            matches!(&e.key, ScVal::Symbol(s) if s.0.as_slice()==name.as_bytes())
                        }) {
                            Some(e) => matches_type(c, &e.val, t),
                            None => matches_type(c, &ScVal::Void, t),
                        }
                    })
            }
        }),
        (Type::Named(name), ScVal::U32(n)) => {
            matches!(c.schemas.get(name), Some(syntax::Schema::Numeric(cases)) if cases.iter().any(|(_,code)| code==n))
        }
        _ => scalar_type(v).as_ref() == Some(ty),
    }
}
fn valid_args(c: &crate::ir::Contract, args: &[ScVal], params: &[(String, Type)]) -> bool {
    args.len() == params.len()
        && args
            .iter()
            .zip(params)
            .all(|(v, (_, ty))| matches_type(c, v, ty))
}
pub fn instance_key(id: &ContractId) -> Rc<LedgerKey> {
    Rc::new(LedgerKey::ContractData(LedgerKeyContractData {
        contract: ScAddress::Contract(id.clone()),
        key: ScVal::LedgerKeyContractInstance,
        durability: ContractDataDurability::Persistent,
    }))
}
pub fn address(id: &ContractId) -> ScVal {
    ScVal::Address(ScAddress::Contract(id.clone()))
}
pub fn format_scval(value: &ScVal) -> String {
    match value {
        ScVal::Address(addr) => format_address(addr),
        ScVal::Vec(Some(items)) => format!(
            "Vec([{}])",
            items
                .iter()
                .map(format_scval)
                .collect::<Vec<_>>()
                .join(", ")
        ),
        ScVal::Map(Some(entries)) => format!(
            "Map([{}])",
            entries
                .iter()
                .map(|entry| format!("{}: {}", format_scval(&entry.key), format_scval(&entry.val)))
                .collect::<Vec<_>>()
                .join(", ")
        ),
        ScVal::ContractInstance(instance) => match &instance.storage {
            Some(entries) => format!(
                "ContractInstance(executable: {:?}, storage: [{}])",
                instance.executable,
                entries
                    .iter()
                    .map(|entry| format!(
                        "{}: {}",
                        format_scval(&entry.key),
                        format_scval(&entry.val)
                    ))
                    .collect::<Vec<_>>()
                    .join(", ")
            ),
            None => format!(
                "ContractInstance(executable: {:?}, storage: None)",
                instance.executable
            ),
        },
        _ => format!("{value:?}"),
    }
}
pub fn format_scvals(values: &[ScVal]) -> String {
    format!(
        "[{}]",
        values
            .iter()
            .map(format_scval)
            .collect::<Vec<_>>()
            .join(", ")
    )
}
pub fn contract(bytes: [u8; 32]) -> ContractId {
    ContractId(Hash(bytes))
}
pub fn default_deployer() -> AccountId {
    AccountId(PublicKey::PublicKeyTypeEd25519(Uint256([0xff; 32])))
}
pub fn default_preimage() -> ContractIdPreimage {
    // Fixed salt whose CreateContractV2-derived contract ID starts with 0xff,
    // preserving the ledger key ordering of the previous [0xff; 32] default ID.
    let mut salt = [0; 32];
    salt[31] = 150;
    ContractIdPreimage::Address(ContractIdPreimageFromAddress {
        address: ScAddress::Account(default_deployer()),
        salt: Uint256(salt),
    })
}
pub fn default_contract_id(h: &Host) -> Result<ContractId> {
    let network_id = h.with_ledger_info(|li| Ok(li.network_id)).map_err(err)?;
    let preimage = HashIdPreimage::ContractId(HashIdPreimageContractId {
        network_id: Hash(network_id),
        contract_id_preimage: default_preimage(),
    });
    let digest: [u8; 32] = Sha256::digest(preimage.to_xdr(Limits::none()).map_err(err)?).into();
    Ok(ContractId(Hash(digest)))
}
fn normalize_deploy_auth(
    mut auth: Vec<(ScAddress, SorobanAuthorizedInvocation)>,
    code: &Hash,
) -> Vec<(ScAddress, SorobanAuthorizedInvocation)> {
    let deployer = ScAddress::Account(default_deployer());
    let preimage = default_preimage();
    for (addr, inv) in &mut auth {
        if *addr == deployer
            && let SorobanAuthorizedFunction::CreateContractV2HostFn(args) = &mut inv.function
            && args.contract_id_preimage == preimage
            && args.executable == ContractExecutable::Wasm(code.clone())
        {
            args.executable = ContractExecutable::Wasm([0; 32].into());
        }
    }
    auth
}
pub fn vector(v: Vec<ScVal>) -> Result<ScVal> {
    Ok(ScVal::Vec(Some(v.try_into().map_err(err)?)))
}
pub fn symbol(s: &str) -> Result<ScVal> {
    Ok(ScVal::Symbol(ScSymbol(s.try_into().map_err(err)?)))
}
pub fn object(h: &Host, id: &ContractId) -> Result<AddressObject> {
    let val = Val::try_from_val(h, &address(id)).map_err(err)?;
    AddressObject::try_from(val).map_err(err)
}
pub fn values(h: &Host, args: &[ScVal]) -> Result<soroban_env_host::VecObject> {
    let vals = args
        .iter()
        .map(|arg| Val::try_from_val(h, arg).map_err(err))
        .collect::<Result<Vec<_>>>()?;
    h.vec_new_from_slice(&vals).map_err(err)
}
pub fn fresh() -> Result<Host> {
    let h = Host::test_host_with_recording_footprint();
    h.set_authorization_entries(vec![]).map_err(err)?;
    h.enable_invocation_metering();
    Ok(h)
}
// A custom authorization scope can have the same arity and wire shape as
// the method arguments. Only the full invocation carries their declarations.
struct LocalCall<'a> {
    id: ContractId,
    method: &'a crate::ir::Func,
    args: Vec<ScVal>,
}

fn auths(
    entries: &[(ScAddress, SorobanAuthorizedInvocation)],
    local: Option<(&LocalCall, &crate::ir::Contract)>,
) -> Result<Binding> {
    Ok(Binding::sequence(
        entries
            .iter()
            .map(|(a, i)| {
                Ok(Binding::sequence(vec![
                    ScVal::Address(a.clone()).into(),
                    auth_tree(i, local)?,
                ]))
            })
            .collect::<Result<_>>()?,
    ))
}
fn auth_tree(
    inv: &SorobanAuthorizedInvocation,
    local: Option<(&LocalCall, &crate::ir::Contract)>,
) -> Result<Binding> {
    let SorobanAuthorizedFunction::ContractFn(call) = &inv.function else {
        return Ok(ScVal::Bytes(
            inv.to_xdr(Limits::none())
                .map_err(err)?
                .try_into()
                .map_err(err)?,
        )
        .into());
    };
    let args = if let Some((executed, c)) = local
        && call.contract_address == ScAddress::Contract(executed.id.clone())
        && call.function_name.0.as_slice() == executed.method.name.as_bytes()
        && call.args.as_slice() == executed.args
    {
        Binding::fields(ScVec(call.args.clone()), &executed.method.params, 0, c)
    } else {
        ScVal::Vec(Some(ScVec(call.args.clone()))).into()
    };
    Ok(Binding::Sequence(
        vec![
            ScVal::Address(call.contract_address.clone()).into(),
            ScVal::Symbol(call.function_name.clone()).into(),
            args,
            Binding::sequence(
                inv.sub_invocations
                    .iter()
                    .map(|i| auth_tree(i, local))
                    .collect::<Result<_>>()?,
            ),
        ],
        Some(Layout::Invocation),
    ))
}

struct Expected {
    at: usize,
    method: String,
    args: Vec<ScVal>,
    result: ScVal,
}
struct Adversary(String);
impl ContractFunctionSet for Adversary {
    fn call(&self, func: &Symbol, h: &Host, _args: &[Val]) -> Option<Val> {
        if ScVal::try_from_val(h, &func.to_val()).ok()? == symbol("__constructor").ok()? {
            return Some(Val::VOID.into());
        }
        match self.0.as_str() {
            "noop" => Some(Val::VOID.into()),
            "malformed" => Some(Val::from_bool(false).into()),
            "reject" => Val::try_from_val(h, &ScVal::Error(ScError::Contract(1))).ok(),
            "trap" => panic!("adversarial contract trapped"),
            _ => None,
        }
    }
}

struct MockFailure {
    expectation: Option<ExpectationFailure>,
    message: String,
}

struct Mock {
    registered_at: usize,
    calls: RefCell<VecDeque<Expected>>,
    failure: Rc<RefCell<Option<MockFailure>>>,
}
impl ContractFunctionSet for Mock {
    fn call(&self, func: &Symbol, h: &Host, args: &[Val]) -> Option<Val> {
        let method = ScVal::try_from_val(h, &func.to_val()).ok()?;
        if method == symbol("__constructor").ok()? {
            return Some(Val::VOID.into());
        }
        let got = args
            .iter()
            .map(|arg| ScVal::try_from_val(h, arg))
            .collect::<std::result::Result<Vec<_>, _>>()
            .ok()?;
        let expected = self.calls.borrow_mut().pop_front();
        if let Some(next) = &expected
            && method == symbol(&next.method).ok()?
            && got == next.args
        {
            if next.result == ScVal::Error(ScError::WasmVm(ScErrorCode::InvalidAction)) {
                panic!("mock contract panicked")
            }
            // A conversion error is a test setup failure. Returning None
            // alone would let the caller catch it as a missing export.
            return Val::try_from_val(h, &next.result)
                .inspect_err(|e| {
                    self.failure
                        .borrow_mut()
                        .get_or_insert_with(|| MockFailure {
                            expectation: None,
                            message: format!("invalid mock response for {}: {e:?}", next.method),
                        });
                })
                .ok();
        }
        let ScVal::Symbol(actual) = &method else {
            return None;
        };
        let kind = ExpectationFailure::UnexpectedMock {
            at: expected.as_ref().map_or(self.registered_at, |next| next.at),
            expected: expected.map(|next| next.method),
            actual: actual.to_utf8_string_lossy(),
        };
        self.failure
            .borrow_mut()
            .get_or_insert_with(|| MockFailure {
                expectation: Some(kind),
                message: format!(
                    "unexpected mock call {} {}",
                    format_scval(&method),
                    format_scvals(&got)
                ),
            });
        None
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum CallMode {
    Normal,
    ExpectFail,
    Try,
}

enum Invocation<'a> {
    Method(&'a str),
    Deploy,
    Dependency(&'a [u8]),
}

#[test]
fn ordinary_observations_reject_shadow_exhaustion() {
    let root = Path::new(".");
    let p =
        compile_contract(syntax::parse("contract C { pub fn ping() {} }", root).unwrap()).unwrap();
    for (cpu, mem, flag) in [
        (1, 40 * 1024 * 1024, "shadow_cpu=true"),
        (100_000_000, 1, "shadow_memory=true"),
    ] {
        let mut t = Test::new(&p.wasm, &p.schema, root).unwrap();
        t.h.set_shadow_budget_limits(cpu, mem).unwrap();
        assert!(t.upload("upload", &p.wasm).unwrap_err().contains(flag));
        for mode in [CallMode::Normal, CallMode::Try, CallMode::ExpectFail] {
            t = Test::new(&p.wasm, &p.schema, root).unwrap();
            let id = t.current.clone();
            t.invoke(&id, None, &[], CallMode::Normal).unwrap();
            t.h.set_shadow_budget_limits(cpu, mem).unwrap();
            let error = t.invoke(&id, Some("ping"), &[], mode).unwrap_err();
            assert!(error.contains(flag), "{error}");
            assert_eq!(t.calls.len(), 1);
        }
    }
}

#[test]
fn duplicate_custom_deployment_preserves_the_occupied_instance_and_code_roles() {
    let root = Path::new(".");
    let p =
        compile_contract(syntax::parse("contract C { pub fn ping() {} }", root).unwrap()).unwrap();
    let foreign = crate::compile("contract D { pub fn pong() {} }").unwrap();
    let mut t = Test::new(&p.wasm, &p.schema, root).unwrap();
    let id = fixture_contract(7);
    t.deploy_dependency(&id, &foreign, &[], CallMode::Normal)
        .unwrap();
    let before = t.h.get_stored_entries().unwrap();
    for mode in [CallMode::Try, CallMode::ExpectFail] {
        assert_eq!(
            t.invoke(&id, None, &[], mode).unwrap(),
            ScVal::Error(ScError::Storage(ScErrorCode::ExistingValue))
        );
        assert_eq!(t.h.get_stored_entries().unwrap(), before);
        assert!(t.root_hash.is_none() && !t.has_instance(&t.current).unwrap());
        assert_eq!(t.calls.len(), 1);
        assert!(t.resources.is_none());
    }
    #[cfg(feature = "meter-harness")]
    {
        t.paired_meter = true;
        assert!(
            t.invoke(&id, None, &[], CallMode::ExpectFail)
                .unwrap_err()
                .contains("cannot meter duplicate")
        );
        assert_eq!(t.calls.len(), 1);
    }
}

// A shrink may change inputs, but cannot move a caught error to another call.
type Rejection = (usize, String, soroban_env_common::Error);

#[derive(PartialEq)]
enum ExpectationFailure {
    Assertion {
        operands: [Option<ScError>; 2],
        rejections: Vec<Rejection>,
    },
    Rejected(String, soroban_env_common::Error),
    Succeeded(String),
    UnexpectedMock {
        at: usize,
        expected: Option<String>,
        actual: String,
    },
    UnusedMock {
        at: usize,
        method: String,
    },
}

#[derive(Default)]
pub struct InvocationTracker {
    finished: Cell<bool>,
    pub recording: Cell<bool>,
    pub entries: RefCell<Vec<SorobanAuthorizationEntry>>,
}

pub struct Test<'a> {
    pub paired_meter: bool,
    #[cfg(feature = "meter-harness")]
    pub raw: Option<harness::RawInvocation>,
    #[cfg(feature = "meter-harness")]
    pub paired_deployment: Option<&'a str>,
    #[cfg(feature = "meter-harness")]
    pub paired_upgrade: Option<(&'a str, &'a [u8])>,
    #[cfg(feature = "meter-harness")]
    pub paired_probe: bool,
    #[cfg(feature = "meter-harness")]
    pub paired_children: Option<&'a BTreeMap<&'static str, &'a [u8]>>,
    discarded: bool,
    site: usize,
    expectation_failed: Option<ExpectationFailure>,
    rejections: Vec<Rejection>,
    pub calls: Vec<trace::Call>,
    observation_start: usize,
    #[cfg(feature = "meter-harness")]
    pub entries: Option<harness::Entries>,
    pub h: Host,
    pub tracker: Rc<InvocationTracker>,
    root: &'a Path,
    pub wasm: &'a [u8],
    pub root_hash: Option<Hash>,
    schema: &'a crate::ir::Contract,
    vars: BTreeMap<String, Binding>,
    mocks: BTreeMap<ContractId, Rc<Mock>>,
    mock_failure: Rc<RefCell<Option<MockFailure>>>,
    pub current: ContractId,
    pub diagnostics: Vec<HostEvent>,
    // Receiver whose pre-call implementation matches the test declarations.
    local_call: Option<LocalCall<'a>>,
    events: Vec<ScVal>,
    pub auth: Vec<(ScAddress, SorobanAuthorizedInvocation)>,
    resources: Option<soroban_env_host::InvocationResources>,
}
impl<'a> Test<'a> {
    fn public_method(&self, name: &str) -> Option<&'a crate::ir::Func> {
        self.schema
            .functions
            .iter()
            .find(|f| f.public && f.name == name)
    }

    // Mutation reports credit failed test expectations, not evaluator or
    // harness errors. Record the distinction before formatting diagnostics.
    fn failed<T>(&mut self, kind: ExpectationFailure, message: impl Into<String>) -> Result<T> {
        self.expectation_failed = Some(kind);
        Err(message.into())
    }
    fn register_test_contract(
        &self,
        id: &ContractId,
        contract: Rc<dyn ContractFunctionSet>,
    ) -> Result<()> {
        if self.has_instance(id)? {
            return Err(format!("contract address already occupied: {id}"));
        }
        let h = &self.h;
        let prev_auth = h.snapshot_auth_manager().map_err(err)?;
        let pending = self.tracker.entries.take();
        let result = h
            .register_test_contract(object(h, id)?, contract)
            .map_err(err);
        let restored = h.set_auth_manager(prev_auth).map_err(err);
        self.tracker.entries.replace(pending);
        restored?;
        result
    }
    fn adversary(&self, id: &ContractId, mode: &str) -> Result<()> {
        if !matches!(mode, "noop" | "malformed" | "reject" | "trap") {
            return Err("expected noop, malformed, reject or trap".into());
        }
        self.register_test_contract(id, Rc::new(Adversary(mode.into())))
    }
    pub fn new(wasm: &'a [u8], schema: &'a crate::ir::Contract, root: &'a Path) -> Result<Self> {
        let tracker = Rc::default();
        let h = Self::observed_host(&tracker)?;
        let current = default_contract_id(&h)?;
        Ok(Self {
            tracker,
            paired_meter: false,
            #[cfg(feature = "meter-harness")]
            raw: None,
            #[cfg(feature = "meter-harness")]
            paired_deployment: None,
            #[cfg(feature = "meter-harness")]
            paired_upgrade: None,
            #[cfg(feature = "meter-harness")]
            paired_probe: false,
            #[cfg(feature = "meter-harness")]
            paired_children: None,
            discarded: false,
            site: 0,
            expectation_failed: None,
            rejections: vec![],
            calls: vec![],
            observation_start: 0,
            #[cfg(feature = "meter-harness")]
            entries: None,
            h,
            root,
            wasm,
            root_hash: None,
            schema,
            current,
            vars: BTreeMap::new(),
            mocks: BTreeMap::new(),
            mock_failure: Default::default(),
            diagnostics: vec![],
            local_call: None,
            events: vec![],
            auth: vec![],
            resources: None,
        })
    }
    fn observed_host(tracker: &Rc<InvocationTracker>) -> Result<Host> {
        let h = fresh()?;
        // The host replaces its previous authorization snapshot only when a
        // top-level frame finishes. Reserved symbols are metered before that
        // frame is entered, so a rejection can leave the last call's auth.
        let tracker = tracker.clone();
        h.set_invocation_hook(Some(Rc::new(move |_, event| {
            if matches!(event, soroban_env_host::InvocationEvent::Finish) {
                tracker.finished.set(true);
                // Host testutils resets entries at this boundary, retaining
                // the mode even on rollback. A rejected symbol has no frame.
                tracker.entries.borrow_mut().clear();
            }
        })))
        .map_err(err)?;
        Ok(h)
    }
    pub fn mock_auth(&self) -> Result<()> {
        self.h.switch_to_recording_auth(false).map_err(err)?;
        self.tracker.recording.set(true);
        self.tracker.entries.borrow_mut().clear();
        Ok(())
    }
    pub fn enforce_auth(&self, entries: Vec<SorobanAuthorizationEntry>) -> Result<()> {
        self.h
            .set_authorization_entries(entries.clone())
            .map_err(err)?;
        self.tracker.recording.set(false);
        self.tracker.entries.replace(entries);
        Ok(())
    }
    fn stored_instance(&self, id: &ContractId) -> Result<Option<Rc<LedgerEntry>>> {
        // A ledger read can restore an archived instance and change its TTL.
        let key = instance_key(id);
        let entries = self.h.get_stored_entries().map_err(err)?;
        Ok(entries
            .into_iter()
            .find(|(k, _)| *k == key)
            .and_then(|(_, entry)| entry.map(|(value, _)| value)))
    }
    pub fn has_instance(&self, id: &ContractId) -> Result<bool> {
        Ok(self.stored_instance(id)?.is_some())
    }
    fn upload(&self, name: &str, wasm: &[u8]) -> Result<Hash> {
        let h = &self.h;
        let result = h.upload_wasm(h.bytes_new_from_slice(wasm).map_err(err)?);
        self.check_observation_budget(name, result.as_ref().err())?;
        let hash = result.map_err(|e| format!("{name}: {e:?}"))?;
        let mut bytes = [0; 32];
        h.bytes_copy_to_slice(hash, 0.into(), &mut bytes)
            .map_err(err)?;
        Ok(Hash(bytes))
    }
    fn install(
        &mut self,
        id: &ContractId,
        source_deployment: bool,
        code: Hash,
        args: &[ScVal],
        #[cfg(feature = "meter-harness")] inputs: &mut harness::Inputs,
    ) -> Result<std::result::Result<(), HostError>> {
        let h = &self.h;
        if source_deployment {
            // Deploy the default target through the real CreateContractV2 host
            // function using the transaction source account so pre-22 and
            // post-22 modules alike run metered creation without leaving a
            // synthetic nonce entry in contract storage.
            let create = HostFunction::CreateContractV2(CreateContractArgsV2 {
                contract_id_preimage: default_preimage(),
                executable: ContractExecutable::Wasm(code),
                constructor_args: args.to_vec().try_into().map_err(err)?,
            });
            h.set_source_account(default_deployer()).map_err(err)?;
            let prev_auth = h.snapshot_auth_manager().map_err(err)?;
            h.switch_to_recording_auth_inherited_from_snapshot(&prev_auth)
                .map_err(err)?;
            #[cfg(feature = "meter-harness")]
            inputs.source_deployment();
            let pending = self.tracker.entries.take();
            let upload = h.get_detailed_last_invocation_resources();
            let outcome = h.invoke_function(create);
            h.set_auth_manager(prev_auth).map_err(err)?;
            self.tracker.entries.replace(pending);
            h.remove_source_account().map_err(err)?;
            self.resources = match (upload, h.get_detailed_last_invocation_resources()) {
                (Some(previous), Some(last))
                    if previous.invocation != last.invocation
                        && format!("{:?}", last.invocation) == "CreateContractEntryPoint" =>
                {
                    h.get_last_invocation_resources()
                }
                _ => None,
            };
            let result = match outcome {
                Ok(val) => {
                    if val != address(id) {
                        return Err(format!(
                            "deployed contract id mismatch: {}",
                            format_scval(&val)
                        ));
                    }
                    Ok(())
                }
                Err(e) => Err(e),
            };
            return Ok(result);
        }
        let key = instance_key(id);
        let entry = LedgerEntry {
            ext: LedgerEntryExt::V0,
            last_modified_ledger_seq: 0,
            data: LedgerEntryData::ContractData(ContractDataEntry {
                ext: ExtensionPoint::V0,
                contract: ScAddress::Contract(id.clone()),
                key: ScVal::LedgerKeyContractInstance,
                durability: ContractDataDurability::Persistent,
                val: ScVal::ContractInstance(ScContractInstance {
                    executable: ContractExecutable::Wasm(code),
                    storage: None,
                }),
            }),
        };
        let args = values(h, args)?;
        let ttl = h
            .with_ledger_info(|li| {
                Ok(li
                    .sequence_number
                    .saturating_add(li.min_persistent_entry_ttl.saturating_sub(1)))
            })
            .map_err(err)?;
        h.add_ledger_entry(&key, &Rc::new(entry), Some(ttl))
            .map_err(err)?;
        // Custom target IDs have no CreateContractV2 preimage. Pre-22 modules
        // skip call_n_internal; do not charge the upload to a constructor.
        let upload = h.get_detailed_last_invocation_resources();
        let result = h.call_constructor_for_stored_contract_unsafe(id, args);
        self.resources = match (upload, h.get_detailed_last_invocation_resources()) {
            (Some(previous), Some(last)) if previous.invocation != last.invocation => {
                h.get_last_invocation_resources()
            }
            _ => None,
        };
        if result.is_err() {
            h.setup_storage_entry(key, None, soroban_env_host::storage::AccessType::ReadWrite)
                .map_err(err)?;
        }
        Ok(result)
    }
    pub fn dependency(&self, name: &str) -> Result<Vec<u8>> {
        #[cfg(feature = "meter-harness")]
        if let Some(bindings) = self.paired_children {
            return bindings
                .get(name)
                .map(|w| w.to_vec())
                .ok_or_else(|| format!("unbound child source {name}"));
        }
        #[cfg(feature = "meter-harness")]
        if let Some((path, wasm)) = self.paired_upgrade
            && path == name
        {
            return Ok(wasm.to_vec());
        }
        let path = dependency_path(self.root, name)?;
        let src = read_dependency(&path)?;
        Source::new(&src, path.parent().unwrap())
            .compile()
            .map_err(|msg| format!("{name}:{msg}"))
    }
    pub fn upload_dependency(&self, name: &str) -> Result<ScVal> {
        let wasm = self.dependency(name)?;
        let hash = self.upload(name, &wasm)?;
        Ok(ScVal::Bytes(hash.0.to_vec().try_into().map_err(err)?))
    }
    pub fn deploy_dependency(
        &mut self,
        id: &ContractId,
        wasm: &[u8],
        args: &[ScVal],
        mode: CallMode,
    ) -> Result<ScVal> {
        self.execute(id, Invocation::Dependency(wasm), args, mode)
    }
    pub fn check_observation_budget(
        &self,
        name: &str,
        error: Option<&HostError>,
    ) -> Result<[bool; 4]> {
        // Recording auth can propagate a shadow error, while debug-only
        // identity, I/O and event snapshots can silently return defaults.
        // A real budget rejection alone is still a measurable outcome.
        let b = self.h.budget_cloned();
        let cpu = b.cpu_limit_exceeded().map_err(err)?;
        let memory = b.mem_limit_exceeded().map_err(err)?;
        let shadow_cpu = b.shadow_cpu_limit_exceeded().map_err(err)?;
        let shadow_memory = b.shadow_mem_limit_exceeded().map_err(err)?;
        if shadow_cpu || shadow_memory {
            let outcome = error.map(|e| e.error);
            return Err(format!(
                "{name}: incomplete host observations: exceeded limits cpu={cpu} memory={memory} shadow_cpu={shadow_cpu} shadow_memory={shadow_memory}; host error={outcome:?}"
            ));
        }
        Ok([cpu, memory, shadow_cpu, shadow_memory])
    }
    pub fn invoke(
        &mut self,
        id: &ContractId,
        method: Option<&str>,
        args: &[ScVal],
        mode: CallMode,
    ) -> Result<ScVal> {
        let action = method.map_or(Invocation::Deploy, Invocation::Method);
        self.execute(id, action, args, mode)
    }

    // An unmetered fixture call or a callback probe can lack a snapshot of
    // the receiver. Inspect the stored code without restoring expired state.
    fn installed_code(&self, id: &ContractId) -> Result<Option<Hash>> {
        Ok(self
            .stored_instance(id)?
            .and_then(|entry| match &entry.data {
                LedgerEntryData::ContractData(ContractDataEntry {
                    val:
                        ScVal::ContractInstance(ScContractInstance {
                            executable: ContractExecutable::Wasm(hash),
                            ..
                        }),
                    ..
                }) => Some(hash.clone()),
                _ => None,
            }))
    }

    fn clear_observations(&mut self) {
        self.local_call = None;
        self.diagnostics.clear();
        self.events.clear();
        self.auth.clear();
        self.observation_start = self.calls.len();
        self.resources = None;
    }

    fn execute(
        &mut self,
        id: &ContractId,
        action: Invocation,
        args: &[ScVal],
        mode: CallMode,
    ) -> Result<ScVal> {
        let paired = self.paired_meter;
        #[cfg(feature = "meter-harness")]
        let paired = paired || self.paired_children.is_some() || self.raw.is_some();
        // A custom ID has no CreateContractV2 preimage. Check occupancy before
        // upload or changing the root code role. Never meter a synthetic error.
        let deployment = !matches!(action, Invocation::Method(_));
        let source_deployment = deployment && *id == default_contract_id(&self.h)?;
        if deployment && !source_deployment && self.has_instance(id)? {
            if paired {
                return Err(format!("cannot meter duplicate custom deployment at {id}"));
            }
            self.clear_observations();
            let error = soroban_env_common::Error::from_type_and_code(
                ScErrorType::Storage,
                ScErrorCode::ExistingValue,
            );
            return self.finish_invocation("__constructor", Err(error.into()), mode);
        }
        // Only deployment requests install instances. A symbol supplied by
        // the test must pass the host's reserved-name checks.
        // Upload is setup, outside the constructor's rollback boundary.
        let (name, deployed_code) = match action {
            Invocation::Method(name) => (name, None),
            Invocation::Deploy => {
                let code = self.upload("upload", self.wasm)?;
                self.root_hash = Some(code.clone());
                ("__constructor", Some(code))
            }
            Invocation::Dependency(wasm) => ("__constructor", Some(self.upload("upload", wasm)?)),
        };
        #[cfg(feature = "meter-harness")]
        if self.paired_children.is_some() {
            // Keep every physical code key until the full role table is known.
            self.root_hash = None;
        }
        // Paired SDK benchmarks measure the selected target only. Verification
        // tracks every explicit call and filters by the installed code hash.
        let observed = id;
        #[cfg(feature = "meter-harness")]
        let observed = if self.paired_probe && name == "protected" && id != &self.current {
            &self.current
        } else {
            observed
        };
        let observed = observed.clone();
        let selected = observed == self.current && !matches!(action, Invocation::Dependency(_));
        let before = if !self.paired_meter || selected {
            Some(trace::snapshot(
                &self.h,
                &observed,
                self.root_hash.as_ref(),
                #[cfg(feature = "meter-harness")]
                self.raw.as_mut().map(|r| &mut r.before),
            )?)
        } else {
            None
        };
        let receiver = match (&deployed_code, &before) {
            (Some(code), _) => Some(code.clone()),
            (_, Some(prior)) if id == &observed => prior.implementation.clone(),
            _ => self.installed_code(id)?,
        };
        self.tracker.finished.set(false);
        // Capture credentials before the host consumes them. Deployments can't
        // witness denial: source accounts use recording, and the host wraps
        // constructor failures at custom addresses in Context(InvalidAction).
        let deny_auth = !deployment
            && !self.tracker.recording.get()
            && self.tracker.entries.borrow().is_empty();
        #[cfg(feature = "meter-harness")]
        let mut inputs = harness::Inputs::capture(self, id, args);
        let result = if let Some(code) = &deployed_code {
            self.install(
                id,
                source_deployment,
                code.clone(),
                args,
                #[cfg(feature = "meter-harness")]
                &mut inputs,
            )?
            .map(|_| Val::VOID.into())
        } else {
            let h = &self.h;
            let target = object(h, id)?;
            let args = values(h, args)?;
            if name == "__check_auth" {
                h.call_account_contract_check_auth(target, args)
            } else {
                h.call(target, Symbol::try_from_val(h, &name).map_err(err)?, args)
            }
        };
        let h = &self.h;
        if !deployment {
            self.resources = h.get_last_invocation_resources();
        }
        // reset() clears both real and shadow counters. Check before
        // interpreting Try/ExpectFail or decoding any nested observations.
        let _exceeded = self.check_observation_budget(name, result.as_ref().err())?;
        #[cfg(feature = "meter-harness")]
        if let Some(raw) = &mut self.raw {
            raw.exceeded = Some(_exceeded);
        }
        self.events.clear();
        self.diagnostics.clear();
        // The host has finalized the invocation meter. Charge trace inspection
        // separately so an exhausted call can still be observed and checked
        // for rollback. reset() clears consumption, preserving both limits.
        h.with_budget(|budget| budget.reset()).map_err(err)?;
        #[cfg(feature = "meter-harness")]
        let inputs = inputs.with_limits(h);
        // Keep diagnostics from the same event snapshot, including failed calls.
        // A later setup upload replaces the host's event buffer.
        for e in h.get_events().map_err(err)?.0 {
            if e.event.type_ == ContractEventType::Diagnostic {
                self.diagnostics.push(e);
                continue;
            }
            if e.failed_call || e.event.type_ != ContractEventType::Contract {
                continue;
            }
            let ContractEventBody::V0(body) = e.event.body;
            let emitter = e.event.contract_id.ok_or("missing contract id")?;
            self.events.push(vector(vec![
                address(&emitter),
                vector(body.topics.to_vec())?,
                body.data,
            ])?);
        }
        let auth = if self.tracker.finished.get() {
            h.get_authenticated_authorizations().map_err(err)?
        } else {
            vec![]
        };
        // Converting diagnostics to XDR also uses the shadow budget. Reject
        // a truncated snapshot before recording the invocation as evidence.
        self.check_observation_budget(name, result.as_ref().err())?;
        #[cfg(feature = "meter-harness")]
        if let Some(raw) = &mut self.raw {
            raw.auth.clone_from(&auth);
        }
        self.auth = match &deployed_code {
            Some(code) => normalize_deploy_auth(auth, code),
            None => auth,
        };
        self.local_call = receiver
            .filter(|code| match &self.root_hash {
                Some(root) => code == root,
                None => code.0 == <[u8; 32]>::from(Sha256::digest(self.wasm)),
            })
            .and_then(|_| self.public_method(name))
            .map(|method| LocalCall {
                id: id.clone(),
                method,
                args: if self.auth.is_empty() {
                    vec![]
                } else {
                    args.to_vec()
                },
            });
        if let Some(prior) = before {
            let cpu = if deployment {
                self.resources.as_ref().map_or(0, |r| r.instructions)
            } else {
                self.resources.as_ref().ok_or("missing meter")?.instructions
            };
            let after = trace::snapshot(
                h,
                &observed,
                self.root_hash.as_ref(),
                #[cfg(feature = "meter-harness")]
                self.raw.as_mut().map(|r| &mut r.after),
            )?;
            if result.is_err() {
                if !self.events.is_empty() {
                    return Err(format!("{name}: failed invocation emitted events"));
                }
                // Paired journals require identical snapshots even on expiry.
                if prior != after {
                    let reads = self.resources.as_ref().map_or(0, |r| r.disk_read_entries);
                    if paired
                        || !h
                            .with_ledger_info(|li| {
                                Ok(prior.only_restored(&after, li, self.root_hash.as_ref(), reads))
                            })
                            .map_err(err)?
                    {
                        return Err(format!("{name}: failed invocation changed storage"));
                    }
                }
            }
            let implementation = deployed_code.or(prior.implementation);
            self.calls.push(trace::Call {
                #[cfg(feature = "meter-harness")]
                expectation: (
                    self.site,
                    match mode {
                        CallMode::Normal => "success",
                        CallMode::ExpectFail => "failure",
                        CallMode::Try => "test",
                    }
                    .into(),
                ),
                #[cfg(feature = "meter-harness")]
                inputs,
                #[cfg(feature = "meter-harness")]
                exceeded: _exceeded,
                #[cfg(feature = "meter-harness")]
                nested: if self.paired_children.is_some() || self.raw.is_some() {
                    harness::nested(h, &self.diagnostics)?
                } else {
                    vec![]
                },
                #[cfg(feature = "meter-harness")]
                callback: if &observed != id {
                    Some(harness::callback_resources(h, &observed, id, args)?)
                } else {
                    None
                },
                #[cfg(feature = "meter-harness")]
                resources: self.resources.clone(),
                id: id.clone(),
                deployment,
                deny_auth,
                success: result.is_ok(),
                before: prior.storage,
                before_code: prior.code,
                code: after.code,
                ledger: h.get_ledger_sequence().map_err(err)?.into(),
                memory: self.resources.as_ref().map_or(0, |r| r.mem_bytes),
                upgrade: if result.is_ok() && implementation != after.implementation {
                    Some(after.implementation.ok_or("missing upgraded code")?)
                } else {
                    None
                },
                implementation,
                name: name.to_owned(),
                args: args.to_vec(),
                events: self.events.clone(),
                storage: after.storage,
                auth: self.auth.clone(),
                outcome: ScVal::try_from_val(
                    h,
                    &result.as_ref().copied().unwrap_or_else(|e| e.error.into()),
                )
                .map_err(err)?,
                cpu,
            });
            #[cfg(feature = "meter-harness")]
            if let Some(entries) = &mut self.entries {
                let call = self.calls.last_mut().unwrap();
                entries.capture(&mut call.before);
                entries.capture(&mut call.storage);
            }
        }
        self.finish_invocation(name, result, mode)
    }
    fn finish_invocation(
        &mut self,
        name: &str,
        result: std::result::Result<Val, HostError>,
        mode: CallMode,
    ) -> Result<ScVal> {
        // Even if the contract caught a mock rejection, fail at the invoking
        // expression before `fails` or `try_call` can consume the host result.
        if let Some(failure) = self.mock_failure.take() {
            self.expectation_failed = failure.expectation;
            return Err(failure.message);
        }
        match (result, mode) {
            (Err(e), CallMode::ExpectFail | CallMode::Try) => {
                // A caught error can reach an assertion through a binding or
                // Boolean expression. Some rejections, including an occupied
                // custom address, happen before a host trace exists.
                self.rejections.push((self.site, name.into(), e.error));
                ScVal::try_from_val(&self.h, &Val::from(e.error)).map_err(err)
            }
            (Err(e), CallMode::Normal) => self.failed(
                ExpectationFailure::Rejected(name.into(), e.error),
                format!("{name}: {:?}", e.error),
            ),
            (Ok(_), CallMode::ExpectFail) => self.failed(
                ExpectationFailure::Succeeded(name.into()),
                format!("{name} succeeded, expected failure"),
            ),
            (Ok(v), CallMode::Normal | CallMode::Try) => {
                ScVal::try_from_val(&self.h, &v).map_err(err)
            }
        }
    }
    fn failed_assertion(&mut self, left: &ScVal, right: &ScVal, message: String) -> Result<()> {
        let rejections = std::mem::take(&mut self.rejections);
        let operands = [left, right].map(|v| match v {
            ScVal::Error(e) => Some(e.clone()),
            _ => None,
        });
        self.failed(
            ExpectationFailure::Assertion {
                operands,
                rejections,
            },
            message,
        )
    }
    pub fn step(&mut self, s: &Expr) -> Result<()> {
        use syntax::{BinaryOp, ExprKind};
        // Recursive loop steps have their own source offsets, even on one line.
        self.site = s.at;
        if self.discarded {
            return Ok(());
        }
        match &s.kind {
            ExprKind::For { index, count, body } => {
                if syntax::TestCase::reserved(index)
                    || self.schema.constants.contains_key(index)
                    || self.vars.contains_key(index)
                {
                    return Err(format!("duplicate or reserved binding {index}"));
                }
                let ScVal::U32(n @ 1..=10000) = self.eval(count)? else {
                    return Err("test loop count must be 1..10000".into());
                };
                let outer = self.vars.clone();
                for i in 0..n {
                    self.vars = outer.clone();
                    self.vars.insert(index.to_owned(), ScVal::U32(i).into());
                    for step in body {
                        self.step(step).map_err(|e| format!("{index}={i}: {e}"))?;
                    }
                }
                self.vars = outer;
            }
            ExprKind::Assert(e)
                if let ExprKind::Binary {
                    op: op @ (BinaryOp::Eq | BinaryOp::Ne),
                    left,
                    right,
                } = &e.kind =>
            {
                #[cfg(feature = "meter-harness")]
                let start = self.calls.len();
                let actual = self.binding(left)?;
                #[cfg(feature = "meter-harness")]
                let end = self.calls.len();
                let expected = self.binding(right)?;
                let (actual, expected) = actual.comparable(expected, self.schema)?;
                let equality = *op == BinaryOp::Eq;
                if (actual == expected) != equality {
                    let message = if equality {
                        format!(
                            "{} returned {}, expected {}",
                            eval::expr_label(left),
                            format_scval(&actual),
                            format_scval(&expected)
                        )
                    } else if let ScVal::Error(e) = &actual {
                        format!("assertion failed: both sides equal Error({e:?})")
                    } else {
                        "assertion failed: Bool(false)".into()
                    };
                    return self.failed_assertion(&actual, &expected, message);
                }
                if !equality {
                    return Ok(());
                }
                // A direct assertion gives a stronger oracle than the call mode.
                // Do not credit an enclosing expression's result to a nested call.
                #[cfg(feature = "meter-harness")]
                if let Some(call) = self.calls[start..end].last_mut() {
                    let expr = match &left.kind {
                        ExprKind::NamespacedCall {
                            ns: syntax::Namespace::Env,
                            name,
                            args,
                        } if name == helper::fails => &args[0],
                        _ => left.as_ref(),
                    };
                    // Postfix expressions such as assets().length share the
                    // receiver's offset, but assert a different value.
                    if matches!(
                        expr.kind,
                        ExprKind::Call { .. }
                            | ExprKind::TryCall { .. }
                            | ExprKind::NamespacedCall { .. }
                            | ExprKind::InterfaceCall { .. }
                    ) && expr.at == call.expectation.0
                    {
                        call.expectation.1 = harness::xdr(&expected);
                    }
                }
            }
            ExprKind::Assert(e) => {
                let v = self.eval(e)?;
                if v != ScVal::Bool(true) {
                    return self.failed_assertion(
                        &v,
                        &ScVal::Bool(true),
                        format!("assertion failed: {}", format_scval(&v)),
                    );
                }
            }
            ExprKind::Assume(e) => {
                let ScVal::Bool(ok) = self.eval(e)? else {
                    return Err("assume expects a Boolean".into());
                };
                self.discarded = !ok;
            }
            ExprKind::Do(e) => {
                if self.eval(e)? != ScVal::Void {
                    return Err("unused test result; use assert, let or `_ =`".into());
                }
            }
            ExprKind::Discard(e) => {
                self.eval(e)?;
            }
            ExprKind::TestLet {
                name,
                annotation,
                value,
            } => {
                let binding = self
                    .binding(value)?
                    .checked(self.schema, annotation.as_deref())?;
                if syntax::TestCase::reserved(name)
                    || self.schema.constants.contains_key(name)
                    || self.vars.insert(name.clone(), binding).is_some()
                {
                    return Err(format!("duplicate or reserved binding {name}"));
                }
            }
            _ => return Err("unexpected test step".into()),
        }
        Ok(())
    }
    pub fn verify_mocks(&mut self) -> Result<()> {
        for m in self.mocks.values() {
            if let Some(next) = m.calls.borrow().front() {
                self.site = next.at;
                self.expectation_failed = Some(ExpectationFailure::UnusedMock {
                    at: next.at,
                    method: next.method.clone(),
                });
                return Err(format!("unused mock expectations: {}", next.method));
            }
        }
        Ok(())
    }
    #[cfg(feature = "meter-harness")]
    pub fn mock_ids(&self) -> impl Iterator<Item = &ContractId> {
        self.mocks.keys()
    }
}
/// Execute a single string containing a contract, tests and optional fixtures
/// on fresh local hosts using protocol 30.
/// Dependency paths are relative to the working directory. Returns the number
/// of tests on success, or an error if none were supplied or any failed.
pub fn run_tests(src: &str) -> Result<usize> {
    run(syntax::SuiteSource::inline(src.to_owned()), Path::new(".")).map(|tests| tests.len())
}
/// Run a contract's tests as `soro test` does and return the passing count.
/// Pass the contract path, not its optional `.test.soro` companion. See
/// [`run_named_tests`] for file discovery.
pub fn run_test_file(path: &Path) -> Result<usize> {
    run_named_tests(path).map(|tests| tests.len())
}
/// Run inline tests followed by tests in the sibling `name.test.soro` file.
/// The contract and any inline tests must be complete before the companion.
/// Put test-only fixtures in the companion.
/// Dependencies resolve relative to the contract file. Returns test names
/// in execution order on success.
/// Missing tests, compilation errors and failed cases return an error.
pub fn run_named_tests(path: &Path) -> Result<Vec<String>> {
    let path = &suite_path(path)?;
    run(read_suite(path)?, path.parent().unwrap_or(Path::new(".")))
}

// Pin the directory for all reads and adjacent locks. Two links to the same
// contract may have different companions, so retain the final filename.
fn suite_path(path: &Path) -> Result<std::path::PathBuf> {
    // Path components discard trailing separators and `/.`, both of which
    // require the preceding entry to be a directory.
    let last = path
        .as_os_str()
        .as_encoded_bytes()
        .rsplit(|&b| std::path::is_separator(char::from(b)))
        .next();
    if matches!(last, Some(b"" | b"." | b"..")) {
        return Err(format!("{}: expected a contract file", path.display()));
    }
    let path = std::path::absolute(path).map_err(err)?;
    if let (Some(name), Some(parent)) = (path.file_name(), path.parent())
        && let Ok(dir) = parent.canonicalize()
    {
        return Ok(dir.join(name));
    }
    // A missing directory may still have a prior report to invalidate.
    Ok(path)
}

// All verification modes reject a dangling or out-of-tree companion. Only
// commands that execute host tests need to open the companion itself.
fn read_contract(path: &Path) -> Result<(String, Option<std::path::PathBuf>)> {
    let src = std::fs::read_to_string(path).map_err(err)?;
    let tests = path.with_extension("test.soro");
    let sidecar = match std::fs::symlink_metadata(&tests) {
        Ok(_) => {
            let root = tests
                .parent()
                .unwrap()
                .join(".")
                .canonicalize()
                .map_err(err)?;
            let target = tests
                .canonicalize()
                .map_err(|e| format!("{}: {e}", tests.display()))?;
            if !target.starts_with(&root) || !target.is_file() {
                return Err(format!(
                    "{}: companion must resolve to a regular file within the contract directory",
                    tests.display()
                ));
            }
            Some(target)
        }
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => None,
        Err(e) => return Err(err(e)),
    };
    Ok((src, sidecar))
}
pub fn read_suite(path: &Path) -> Result<syntax::SuiteSource> {
    let (src, companion) = read_contract(path)?;
    let tests = companion
        .map(std::fs::read_to_string)
        .transpose()
        .map_err(|e| format!("{}: {e}", path.with_extension("test.soro").display()))?;
    Ok(syntax::SuiteSource::new(src, tests.as_deref()))
}
pub struct Program {
    pub wasm: Vec<u8>,
    pub schema: crate::ir::Contract,
    checks: std::sync::Arc<verification::observe::Checks>,
}
pub fn compile_contract(c: syntax::Contract) -> crate::Result<Program> {
    let ir = crate::ir::check(crate::modules::expand(c)?)?;
    Ok(Program::from_release(crate::certora::Release::new(ir, false)?).0)
}
impl Program {
    fn from_release(release: crate::certora::Release) -> (Self, crate::guarantees::Guarantees) {
        let (wasm, schema, guarantees) = release.into_parts();
        let program = Self {
            wasm,
            schema,
            checks: verification::observe::Checks::new(&guarantees).into(),
        };
        (program, guarantees)
    }
}
struct Suite<'a> {
    program: Program,
    fixtures: BTreeMap<String, Program>,
    tests: Vec<syntax::TestCase>,
    root: &'a Path,
    input: &'a syntax::SuiteSource,
    sources: crate::diagnostic::SourceMap,
    expanded: Option<syntax::Contract>,
}
impl<'a> Suite<'a> {
    // Verification acquires the report lock between parsing and compilation.
    // Inspect the checked root here so only verification pays for an audit.
    fn compile<T>(
        root: &'a Path,
        input: &'a syntax::SuiteSource,
        ast: syntax::SuiteAst,
        options: &verification::Options,
        inspect: impl FnOnce(&crate::certora::Release, &crate::diagnostic::SourceMap) -> T,
    ) -> Result<(Self, crate::guarantees::Guarantees, T)> {
        let sources = ast.sources;
        let diagnostic = |e| input.diagnostic_in(&sources, e);
        let source = crate::modules::expand(ast.contract).map_err(diagnostic)?;
        // Type checking rewrites the contract. Mutations need exactly the
        // imports and expanded policy guards used for this release.
        let expanded = (options.mode == verification::Mode::Deep).then(|| source.clone());
        let ir = crate::ir::check(source).map_err(diagnostic)?;
        let release =
            crate::certora::Release::new(ir, options.accept_bounded_i128).map_err(diagnostic)?;
        let inspected = inspect(&release, &sources);
        let (program, guarantees) = Program::from_release(release);
        let mut fixtures = BTreeMap::new();
        for (name, fixture) in ast.fixtures {
            // Contract-wide errors use offset zero. The base already compiled,
            // so anchor these errors to the fixture that introduced them.
            let program = compile_contract(fixture.contract)
                .map_err(|(at, msg)| diagnostic((if at == 0 { fixture.at } else { at }, msg)))?;
            fixtures.insert(name, program);
        }
        Ok((
            Self {
                program,
                fixtures,
                tests: ast.tests,
                root,
                input,
                sources,
                expanded,
            },
            guarantees,
            inspected,
        ))
    }
}
fn run(input: syntax::SuiteSource, root: &Path) -> Result<Vec<String>> {
    let ast = input.parse(root)?;
    let (suite, _, ()) = Suite::compile(root, &input, ast, &Default::default(), |_, _| ())?;
    suite.test()
}
