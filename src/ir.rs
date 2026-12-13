//! Source-located, structured contract IR. No WASM or host ABI details.
use crate::{Result, syntax::*};
use std::collections::{BTreeMap as Map, BTreeSet as Set};

#[derive(Debug, Clone, Copy, PartialEq)]
pub enum Kind {
    Builtin,
    Fold,
    Call,
    TryCall,
    Value,
    Read,
    Default,
    Require,
    Checked,
    LocalCall,
    Construct,
    Field,
    Variant,
    Match,
    Branch,
    Compare,
    Logic,
}
#[derive(Debug, Clone)]
pub struct Info {
    pub ty: String,
    pub kind: Kind,
}
pub struct Typed {
    pub contract: Contract,
    pub order: Vec<String>,
    effects: Map<String, Set<String>>,
}
impl Typed {
    pub fn report(&self) -> String {
        let mut out = String::new();
        for (name, effects) in &self.effects {
            out += &format!(
                "{name}: {}\n",
                effects.iter().cloned().collect::<Vec<_>>().join(", ")
            );
        }
        out
    }
}
struct Checker<'a> {
    c: &'a Contract,
    locals: Map<String, String>,
    effects: Set<String>,
    calls: Set<String>,
}
fn expect(t: &str, want: &str, at: usize) -> Result<()> {
    if t == want {
        Ok(())
    } else {
        Err((at, format!("expected {want}, found {t}")))
    }
}
fn mark(e: &mut Expr, kind: Kind, ty: &str) {
    e.info = Some(Info {
        kind,
        ty: ty.into(),
    })
}
impl Checker<'_> {
    fn error(&mut self, n: &str, at: usize) -> Result<()> {
        if n == "trap" || n.starts_with('"') {
            self.effects.insert("trap:explicit".into());
            return Ok(());
        }
        if !self.c.errors.contains_key(n) {
            return Err((at, format!("unknown error `{n}`")));
        }
        self.effects.insert(format!("fail:{n}"));
        Ok(())
    }
    fn args(&mut self, args: &mut [Expr], params: &[(String, String)], at: usize) -> Result<()> {
        if args.len() != params.len() {
            return Err((at, "wrong argument count".into()));
        }
        for (arg, (_, t)) in args.iter_mut().zip(params) {
            self.typed(arg, t)?
        }
        Ok(())
    }
    fn key(&mut self, name: &str, args: &mut [Expr], at: usize) -> Result<String> {
        let st = self
            .c
            .storage
            .get(name)
            .ok_or((at, format!("unknown storage `{name}`")))?;
        if st.indices.len() != args.len() {
            return Err((at, "storage key arity mismatch".into()));
        }
        for (arg, t) in args.iter_mut().zip(&st.indices) {
            self.typed(arg, t)?
        }
        Ok(st.ty.clone())
    }
    fn typed(&mut self, e: &mut Expr, want: &str) -> Result<()> {
        let t = self.expr(e)?;
        expect(&t, want, e.at)
    }
    fn expr(&mut self, e: &mut Expr) -> Result<String> {
        use Kind::*;
        let a = &mut e.args;
        let at = e.at;
        let op = e.op.as_str();
        let (kind, t) = match op {
            "@bn_fr_inv" if a.len() == 1 => {
                self.typed(&mut a[0], "u256")?;
                (Builtin, "u256".into())
            }
            "@bn_fr_mul" | "@bn_fr_sub" | "@bn_fr_add" if a.len() == 2 => {
                self.typed(&mut a[0], "u256")?;
                self.typed(&mut a[1], "u256")?;
                (Builtin, "u256".into())
            }
            "@bls_mds3" | "@bls_rounds3" | "@bn_diag4" | "@bn_rounds4" if a.is_empty() => {
                (Builtin, "Vec<Val>".into())
            }
            "@poseidon" | "@poseidon2" if a.len() == 8 => {
                for (arg, t) in a.iter_mut().zip([
                    "Vec<u256>",
                    "Symbol",
                    "u32",
                    "u32",
                    "u32",
                    "u32",
                    "Vec<Val>",
                    "Vec<Val>",
                ]) {
                    self.typed(arg, t)?;
                }
                (Builtin, "Vec<u256>".into())
            }
            "@hex" if a.len() == 1 && a[0].op.starts_with('"') => {
                self.typed(&mut a[0], "String")?;
                let digits = a[0].op.trim_matches('"');
                if digits.is_empty()
                    || !digits.len().is_multiple_of(2)
                    || !digits.bytes().all(|b| b.is_ascii_hexdigit())
                {
                    return Err((at, "expected complete hexadecimal bytes".into()));
                }
                (Builtin, format!("Bytes{}", digits.len() / 2))
            }
            "@delegated_signers" if a.is_empty() => {
                self.effects.insert("read:delegates".into());
                (Builtin, "Vec<Address>".into())
            }
            "@delegate_auth" if a.len() == 1 => {
                self.typed(&mut a[0], "Address")?;
                self.effects.insert("delegate_auth".into());
                (Builtin, "void".into())
            }
            "@log" if a.len() == 2 && a[0].op.starts_with('"') => {
                self.typed(&mut a[0], "String")?;
                self.expr(&mut a[1])?;
                self.effects.insert("log".into());
                (Builtin, "void".into())
            }
            "@verify_ml_dsa_65" if a.len() == 4 => {
                for (arg, ty) in a
                    .iter_mut()
                    .zip(["Bytes1952", "Bytes32", "Bytes3309", "Bytes"])
                {
                    self.typed(arg, ty)?;
                }
                self.effects.insert("trap:signature".into());
                (Builtin, "void".into())
            }
            "@empty_bytes" if a.is_empty() => (Builtin, "Bytes".into()),
            "@as_u128" if a.len() == 1 => {
                self.typed(&mut a[0], "i128")?;
                self.effects.insert("trap:arithmetic".into());
                (Builtin, "u128".into())
            }
            "@leading_zeros" if a.len() == 1 => {
                self.typed(&mut a[0], "u32")?;
                (Builtin, "u32".into())
            }
            "@bit_or" | "@bit_and" | "@shift_right" if a.len() == 2 => {
                self.typed(&mut a[0], "u32")?;
                self.typed(&mut a[1], "u32")?;
                if op == "@shift_right" {
                    self.effects.insert("trap:arithmetic".into());
                }
                (Builtin, "u32".into())
            }
            "@utf8" if a.len() == 1 => {
                self.typed(&mut a[0], "Bytes")?;
                self.effects.insert("trap:decode".into());
                (Builtin, "String".into())
            }
            "@some" if a.len() == 1 => {
                let t = self.expr(&mut a[0])?;
                if !option_element(self.c, &t) {
                    return Err((at, "unsupported option element".into()));
                }
                (Builtin, format!("Option<{t}>"))
            }
            _ if op.starts_with("@none$") && a.is_empty() => {
                let t = &op[6..];
                if !option_element(self.c, t) {
                    return Err((at, "unsupported option element".into()));
                }
                (Builtin, format!("Option<{t}>"))
            }
            "@to_xdr" if a.len() == 1 => {
                self.expr(&mut a[0])?;
                (Builtin, "Bytes".into())
            }
            "@from_xdr" if a.len() == 1 => {
                self.typed(&mut a[0], "Bytes")?;
                self.effects.insert("trap:decode".into());
                (Builtin, "Val".into())
            }
            "@is_map" if a.len() == 1 => {
                self.typed(&mut a[0], "Val")?;
                (Builtin, "bool".into())
            }
            "@sha256" if a.len() == 1 => {
                self.typed(&mut a[0], "Bytes")?;
                (Builtin, "Bytes32".into())
            }
            "@empty_map" if a.is_empty() => (Builtin, "AmountMap".into()),
            _ if op.starts_with("@empty_map$") && a.is_empty() => {
                let ty = &op[11..];
                if !valid_type(self.c, ty) {
                    return Err((at, "invalid map entry type".into()));
                }
                (Builtin, ty.into())
            }
            "@deployed_address" if a.len() == 1 => {
                self.typed(&mut a[0], "Bytes32")?;
                (Builtin, "Address".into())
            }
            "@empty_indices" if a.is_empty() => (Builtin, "IndexMap".into()),
            "@empty_weights" if a.is_empty() => (Builtin, "WeightMap".into()),
            "@empty_address_lists" if a.is_empty() => (Builtin, "AddressListMap".into()),
            "@as_u64" if a.len() == 1 => {
                self.typed(&mut a[0], "i128")?;
                self.effects.insert("trap:arithmetic".into());
                (Builtin, "u64".into())
            }
            "@authorize_calls" if a.len() == 1 => {
                self.typed(&mut a[0], "Vec<Val>")?;
                self.effects.insert("authorize_calls".into());
                (Builtin, "void".into())
            }
            "@invoke" if a.len() == 3 => {
                self.typed(&mut a[0], "Address")?;
                self.typed(&mut a[1], "Symbol")?;
                self.typed(&mut a[2], "Vec<Val>")?;
                self.effects.insert("call:dynamic".into());
                (Builtin, "Val".into())
            }
            "@is_i128" | "@is_bool" if a.len() == 1 => {
                self.typed(&mut a[0], "Val")?;
                (Builtin, "bool".into())
            }
            "@is_some" | "@unwrap" if a.len() == 1 => {
                let opt = self.expr(&mut a[0])?;
                let inner = opt
                    .strip_prefix("Option<")
                    .and_then(|s| s.strip_suffix('>'))
                    .ok_or((at, "expected option".into()))?;
                if op == "@unwrap" {
                    self.effects.insert("trap:unwrap".into());
                    (Builtin, inner.into())
                } else {
                    (Builtin, "bool".into())
                }
            }
            "@keys" if a.len() == 1 => {
                let map = self.expr(&mut a[0])?;
                let (key, _) = map_types(&map).ok_or((at, "expected map".into()))?;
                (Builtin, format!("Vec<{key}>"))
            }
            "@erase" if a.len() == 2 => {
                self.typed(&mut a[0], "IndexMap")?;
                self.typed(&mut a[1], "u32")?;
                (Builtin, "IndexMap".into())
            }
            "@values" => {
                for arg in a {
                    self.expr(arg)?;
                }
                (Builtin, "Vec<Val>".into())
            }
            "@wide" if a.len() == 1 => {
                if !matches!(self.expr(&mut a[0])?.as_str(), "u32" | "u64") {
                    return Err((at, "wide expects u32 or u64".into()));
                }
                (Builtin, "i128".into())
            }
            "@mul_div" | "@mul_rem" if a.len() == 3 => {
                for arg in a {
                    self.typed(arg, "i128")?;
                }
                self.effects.insert("trap:arithmetic".into());
                (Builtin, "i128".into())
            }
            _ if op.starts_with("@empty_vec$") && a.is_empty() => {
                let t = &op[11..];
                if !matches!(
                    t,
                    "Address" | "u32" | "i128" | "Val" | "String" | "Symbol" | "u256" | "Bytes"
                ) && byte_length(t).is_none()
                    && !self.c.records.contains_key(t)
                    && !self.c.schemas.contains_key(t)
                {
                    return Err((at, "unsupported vector element".into()));
                }
                (Builtin, format!("Vec<{t}>"))
            }
            "@push" | "@prepend" if a.len() == 2 => {
                let vector = self.expr(&mut a[0])?;
                self.typed(
                    &mut a[1],
                    element(&vector).ok_or((at, "expected vector".into()))?,
                )?;
                (Builtin, vector)
            }
            "@plus_seconds" if a.len() == 2 => {
                self.typed(&mut a[0], "u64")?;
                self.typed(&mut a[1], "u32")?;
                self.effects.insert("trap:arithmetic".into());
                (Builtin, "u64".into())
            }
            "@amount" if a.len() == 1 => {
                self.typed(&mut a[0], "AddressAmount")?;
                (Builtin, "i128".into())
            }
            "@lookup" | "@put" if a.len() == 3 => {
                let map = self.expr(&mut a[0])?;
                let (key, value) = map_types(&map).ok_or((at, "expected map".into()))?;
                self.typed(&mut a[1], key)?;
                self.typed(&mut a[2], value)?;
                (Builtin, if op == "@put" { map } else { value.into() })
            }
            _ if op.starts_with("@fixed$") && a.len() == 1 && byte_length(&op[7..]).is_some() => {
                self.typed(&mut a[0], "Bytes")?;
                self.effects.insert("trap:decode".into());
                (Builtin, op[7..].into())
            }
            _ if op.starts_with("@decode$") && a.len() == 1 => {
                let t = &op[8..];
                if !matches!(t, "Symbol" | "i128" | "Values" | "Fields" | "Bytes")
                    && !self.c.records.contains_key(t)
                {
                    return Err((at, "unsupported decode target".into()));
                }
                self.typed(&mut a[0], "Val")?;
                self.effects.insert("trap:decode".into());
                (
                    Builtin,
                    match t {
                        "Values" => "Vec<Val>",
                        "Fields" => "Map<Symbol,Val>",
                        _ => t,
                    }
                    .into(),
                )
            }
            "network_id" => {
                self.effects.insert("read:network".into());
                (Builtin, "Bytes32".into())
            }
            "ledger_timestamp" => {
                self.effects.insert("read:timestamp".into());
                (Builtin, "u64".into())
            }
            "unit" => (Builtin, "Unit".into()),
            "@void_val" if a.is_empty() => (Builtin, "Val".into()),
            "no_id" => (Builtin, "OptionalId".into()),
            "@present" | "@optional" if a.len() == 1 => {
                let n = a[0].op.trim_start_matches('#').to_owned();
                let t = self.key(&n, &mut a[0].args, at)?;
                mark(&mut a[0], Read, &format!("Option<{t}>"));
                self.effects.insert(format!("read:{n}"));
                (
                    Builtin,
                    if op == "@present" {
                        "bool".into()
                    } else {
                        format!("Option<{t}>")
                    },
                )
            }
            "@fold" | "@repeat" if a.len() == 3 => {
                let vec = self.expr(&mut a[0])?;
                let elem = if op == "@repeat" {
                    expect(&vec, "u32", at)?;
                    None
                } else {
                    Some(element(&vec).ok_or((at, "expected vector".into()))?)
                };
                let acc = self.expr(&mut a[1])?;
                let step = self
                    .c
                    .functions
                    .iter()
                    .find(|f| {
                        f.name == a[2].op && a[2].args.is_empty() && f.name != "__constructor"
                    })
                    .ok_or((at, "expected step function".into()))?;
                if step
                    .params
                    .iter()
                    .map(|p| p.1.as_str())
                    .ne(std::iter::once(acc.as_str()).chain(elem).chain(["u32"]))
                    || step.output != acc
                {
                    return Err((
                        at,
                        "step must take (accumulator, [item,] index) and return accumulator".into(),
                    ));
                }
                self.calls.insert(step.name.clone());
                mark(&mut a[2], LocalCall, &acc);
                (Fold, acc)
            }
            "@vec" | "@len" | "@contains" | "@get" | "@remove" | "@upgrade" | "@deploy"
            | "@sqrt" | "@pair" | "@verify_ed25519" | "@verify_secp256r1" | "@strkey"
            | "@bytes" | "@concat" | "@keccak256" | "@bls_hash_g2" | "@bls_pairing" | "@slice"
            | "@from_be" | "@to_be" | "@wrapping_add" | "@g1_add" | "@g1_mul" | "@bn_pairing"
            | "@reverse" | "@byte_at" | "@set_byte" | "@vec_set" | "@index_of" => {
                let types = a
                    .iter_mut()
                    .map(|arg| self.expr(arg))
                    .collect::<Result<Vec<_>>>()?;
                let names = types.iter().map(String::as_str).collect::<Vec<_>>();
                let t = match (op, names.as_slice()) {
                    ("@vec", [first, ..]) if names.iter().all(|s| s == first) => {
                        format!("Vec<{first}>")
                    }
                    ("@len", [v]) if element(v).is_some() => "u32".into(),
                    ("@len", [t]) if *t == "Bytes" || map_types(t).is_some() => "u32".into(),
                    ("@slice", ["Bytes", "u32", "u32"]) => "Bytes".into(),
                    ("@slice", [v, "u32", "u32"]) if element(v).is_some() => v.to_string(),
                    ("@reverse", ["Bytes"]) => "Bytes".into(),
                    ("@byte_at", ["Bytes", "u32"]) => "u32".into(),
                    ("@set_byte", ["Bytes", "u32", "u32"]) => "Bytes".into(),
                    ("@vec_set", [v, "u32", item]) if element(v) == Some(*item) => (*v).into(),
                    ("@from_be", ["Bytes"]) => "u256".into(),
                    ("@to_be", ["u256"]) => "Bytes".into(),
                    ("@wrapping_add", ["u256", "u256"]) => "u256".into(),
                    ("@bls_hash_g2", ["Bytes", "Bytes"]) => "Bytes192".into(),
                    ("@bls_pairing", ["Vec<Bytes96>", "Vec<Bytes192>"]) => "bool".into(),
                    ("@bn_pairing", ["Vec<Bytes64>", "Vec<Bytes128>"]) => "bool".into(),
                    ("@g1_add", [x, y]) if x == y && matches!(*x, "Bytes64" | "Bytes96") => {
                        x.to_string()
                    }
                    ("@g1_mul", [x @ ("Bytes64" | "Bytes96"), "u256"]) => x.to_string(),
                    ("@contains", [v, t]) if element(v) == Some(*t) => "bool".into(),
                    ("@index_of", [v, t]) if element(v) == Some(*t) => "Option<u32>".into(),
                    ("@get", [v, "u32"]) if element(v).is_some() => element(v).unwrap().into(),
                    ("@get", [v, "u32"]) => {
                        let Some(Schema::Tuple(fields)) = self.c.schemas.get(*v) else {
                            return Err((at, "expected vector or tuple struct".into()));
                        };
                        a[1].op
                            .replace('_', "")
                            .parse::<usize>()
                            .ok()
                            .and_then(|i| fields.get(i))
                            .cloned()
                            .ok_or((at, "tuple field requires an in-range literal index".into()))?
                    }
                    ("@remove", [v, "u32"]) if element(v).is_some() => v.to_string(),
                    ("@upgrade", ["Bytes32"]) => {
                        self.effects.insert("upgrade".into());
                        "void".into()
                    }
                    ("@strkey", ["Address"]) => "String".into(),
                    ("@bytes", [t]) if *t == "String" || byte_length(t).is_some() => "Bytes".into(),
                    ("@concat", ["Bytes", "Bytes"]) => "Bytes".into(),
                    ("@keccak256", ["Bytes"]) => "Bytes32".into(),
                    ("@deploy", ["Bytes32", "Bytes32", args])
                        if *args == "Vec<Val>" || args.starts_with("Tuple<") =>
                    {
                        self.effects.insert("deploy".into());
                        "Address".into()
                    }
                    ("@verify_ed25519", ["Bytes32", "Bytes32" | "Bytes", "Bytes64"])
                    | ("@verify_secp256r1", ["Bytes65", "Bytes32", "Bytes64"]) => {
                        self.effects.insert("trap:signature".into());
                        "void".into()
                    }
                    ("@pair", ["i128", "i128"]) => "Pair".into(),
                    ("@pair", ["Address", "i128"]) => "AddressAmount".into(),
                    ("@sqrt", ["i128"]) => {
                        self.effects.insert("trap:arithmetic".into());
                        "i128".into()
                    }
                    _ => return Err((at, format!("invalid arguments for {op}"))),
                };
                (Builtin, t)
            }
            _ if op.ends_with("i32") && op.as_bytes()[0].is_ascii_digit() => {
                op[..op.len() - 3]
                    .parse::<i32>()
                    .map_err(|_| (at, "invalid i32 literal".into()))?;
                (Builtin, "i32".into())
            }
            "self" => (Value, "Address".into()),
            "ledger_sequence" | "max_live_until_ledger" => {
                self.effects.insert("read:sequence".into());
                (Value, "u32".into())
            }
            "@tuple" => {
                let parts = a
                    .iter_mut()
                    .map(|arg| self.expr(arg))
                    .collect::<Result<Vec<_>>>()?;
                (Construct, format!("Tuple<{}>", parts.join(",")))
            }
            "@address" | "@muxed_id" => {
                if a.len() != 1 {
                    return Err((at, "expected one muxed address".into()));
                }
                self.typed(&mut a[0], "MuxedAddress")?;
                (
                    Field,
                    if op == "@address" {
                        "Address"
                    } else {
                        "OptionalId"
                    }
                    .into(),
                )
            }
            _ if op.starts_with("call:") || op.starts_with("try:") => {
                let (mode, name) = op.split_once(':').unwrap();
                let f = self
                    .c
                    .interfaces
                    .get(name)
                    .ok_or((at, format!("unknown interface method {name}")))?;
                self.typed(&mut a[0], "Address")?;
                self.args(&mut a[1..], &f.params, at)?;
                self.effects.insert(op.to_string());
                if mode == "try" {
                    match f.output.as_str() {
                        "void" => (TryCall, "Outcome".into()),
                        "u64" | "u32" | "i128" | "Address" | "bool" => {
                            (TryCall, format!("Option<{}>", f.output))
                        }
                        _ => return Err((at, "unsupported recoverable result type".into())),
                    }
                } else {
                    (Call, f.output.clone())
                }
            }
            _ if op.ends_with("u128") && op.as_bytes()[0].is_ascii_digit() => {
                op[..op.len() - 4]
                    .replace('_', "")
                    .parse::<u128>()
                    .map_err(|_| (at, "invalid u128 literal".into()))?;
                (Value, "u128".into())
            }
            _ if op.ends_with("i128") && op.as_bytes()[0].is_ascii_digit() => {
                op[..op.len() - 4]
                    .replace('_', "")
                    .parse::<i128>()
                    .map_err(|_| (at, "invalid i128 literal".into()))?;
                (Value, "i128".into())
            }
            _ if op == "??" || op.starts_with("require:") => {
                let target = &mut a[0];
                let name = target.op.trim_start_matches('#').to_string();
                let t = self.key(&name, &mut target.args, at)?;
                self.effects.insert(format!("read:{name}"));
                mark(target, Read, &format!("Option<{t}>"));
                if op == "??" {
                    self.typed(&mut a[1], &t)?;
                    (Default, t)
                } else {
                    self.error(&op[8..], at)?;
                    (Require, t)
                }
            }
            "+" | "-" | "*" | "/" => {
                let t = self.expr(&mut a[0])?;
                if !matches!(t.as_str(), "i128" | "u128" | "u32" | "i32") {
                    return Err((at, "expected integer operands".into()));
                }
                self.typed(&mut a[1], &t)?;
                self.effects.insert("trap:arithmetic".into());
                (Checked, t)
            }
            "==" | "!=" | "<" | "<=" | ">" | ">=" => {
                let t = self.expr(&mut a[0])?;
                if t.starts_with("Option<") && !matches!(op, "==" | "!=") {
                    return Err((at, "options support only equality comparisons".into()));
                }
                self.typed(&mut a[1], &t)?;
                (Compare, "bool".into())
            }
            "!" | "&&" | "||" => {
                for arg in a {
                    self.typed(arg, "bool")?
                }
                (Logic, "bool".into())
            }
            "if:" => {
                self.typed(&mut a[0], "bool")?;
                let t = self.expr(&mut a[1])?;
                self.typed(&mut a[2], &t)?;
                (Branch, t)
            }
            "match:" => {
                let t = self.expr(&mut a[0])?;
                let mut variants = self
                    .c
                    .variants(&t)
                    .ok_or((at, "match needs an enum or union".into()))?;
                let mut result: Option<String> = None;
                for arm in &mut a[1..] {
                    let i = variants
                        .iter()
                        .position(|n| n == &arm.op)
                        .ok_or((arm.at, "unknown or repeated variant".into()))?;
                    variants.remove(i);
                    let (body, bindings) = arm.args.split_first_mut().unwrap();
                    if !bindings.is_empty() {
                        let Some(Schema::Union(cases)) = self.c.schemas.get(&t) else {
                            return Err((arm.at, "only union cases have payloads".into()));
                        };
                        let (_, fields) = cases.iter().find(|(n, _)| n == &arm.op).unwrap();
                        if fields.len() != bindings.len() {
                            return Err((arm.at, "wrong number of payload bindings".into()));
                        }
                        for (binding, field) in bindings.iter_mut().zip(fields) {
                            let n = &binding.op;
                            if reserved(n)
                                || self.c.storage.contains_key(n)
                                || self.locals.insert(n.clone(), field.clone()).is_some()
                            {
                                return Err((binding.at, "duplicate binding".into()));
                            }
                            mark(binding, Value, field);
                        }
                    }
                    let t = self.expr(body)?;
                    for binding in bindings {
                        self.locals.remove(&binding.op);
                    }
                    if let Some(prev) = &result {
                        expect(&t, prev, arm.at)?
                    }
                    mark(arm, Branch, &t);
                    result = Some(t);
                }
                if !variants.is_empty() {
                    return Err((at, format!("missing variants: {}", variants.join(", "))));
                }
                (Match, result.unwrap())
            }
            _ if op.starts_with('.') => {
                let field = &op[1..];
                let (base, payload) = a.split_first_mut().unwrap();
                if let Some(Schema::Union(cases)) = self.c.schemas.get(&base.op) {
                    let (_, types) = cases
                        .iter()
                        .find(|(name, _)| name == field)
                        .ok_or((at, "unknown union variant".into()))?;
                    if payload.len() != types.len() {
                        return Err((at, "wrong union payload length".into()));
                    }
                    for (arg, ty) in payload.iter_mut().zip(types) {
                        self.typed(arg, ty)?;
                    }
                    let t = base.op.clone();
                    mark(base, Value, &t);
                    (Variant, t)
                } else if !payload.is_empty() {
                    return Err((at, "only union variants take payloads".into()));
                } else if let Some(Schema::Numeric(v)) = self.c.schemas.get(&base.op) {
                    if !v.iter().any(|(n, _)| n == field) {
                        return Err((at, "unknown numeric variant".into()));
                    }
                    let t = base.op.clone();
                    mark(base, Value, &t);
                    (Variant, t)
                } else if let Some(v) = self.c.enums.get(&base.op) {
                    if !v.iter().any(|n| n == field) {
                        return Err((at, "unknown variant".into()));
                    }
                    let t = base.op.clone();
                    mark(base, Value, &t);
                    (Variant, t)
                } else {
                    let t = self.expr(base)?;
                    let (_, field_ty) = self
                        .c
                        .records
                        .get(&t)
                        .and_then(|fs| fs.iter().find(|(n, _)| n == field))
                        .ok_or((at, "unknown field".into()))?;
                    (Field, field_ty.clone())
                }
            }
            _ if op.starts_with('@') => {
                let n = &op[1..];
                if let Some(fields) = self.c.records.get(n) {
                    self.args(a, fields, at)?;
                    (Construct, n.into())
                } else if let Some(Schema::Tuple(fields)) = self.c.schemas.get(n) {
                    if fields.len() != a.len() {
                        return Err((at, "wrong tuple field count".into()));
                    }
                    for (arg, field) in a.iter_mut().zip(fields) {
                        self.typed(arg, field)?;
                    }
                    (Construct, n.into())
                } else {
                    let f = self
                        .c
                        .functions
                        .iter()
                        .find(|f| f.name == n && n != "__constructor")
                        .ok_or((at, format!("unknown function `{n}`")))?;
                    self.args(a, &f.params, at)?;
                    self.calls.insert(n.into());
                    (LocalCall, f.output.clone())
                }
            }
            "true" | "false" => (Value, "bool".into()),
            _ if op.starts_with('\'') => (Value, "Symbol".into()),
            _ if op.starts_with('"') => (Value, "String".into()),
            _ if op.as_bytes()[0].is_ascii_digit() => {
                op.replace('_', "")
                    .parse::<u32>()
                    .map_err(|_| (at, "invalid u32 literal".into()))?;
                (Value, "u32".into())
            }
            _ => (
                Value,
                self.locals
                    .get(op)
                    .ok_or((at, format!("unknown value `{op}`")))?
                    .clone(),
            ),
        };
        mark(e, kind, &t);
        Ok(t)
    }
    // Lower a checked event to the same topics and payload as a raw emit.
    // The WASM and Lean backends then share the exact same field order.
    fn event(&mut self, name: &str, args: &mut Vec<Expr>, at: usize) -> Result<()> {
        let event = self
            .c
            .events
            .get(name)
            .ok_or_else(|| (at, format!("unknown event `{name}`")))?;
        self.args(args, &event.fields, at)?;
        let mut data = args.split_off(event.topics);
        let mut prefix = Vec::new();
        for symbol in &event.prefix {
            let mut e = Expr {
                op: format!("'{symbol}'"),
                args: vec![],
                at,
                info: None,
            };
            mark(&mut e, Kind::Value, "Symbol");
            prefix.push(e);
        }
        args.splice(..0, prefix);
        let (op, kind, ty) = match event.format {
            EventFormat::Single => {
                if let Some(value) = data.pop() {
                    args.push(value);
                    return Ok(());
                }
                ("unit".into(), Kind::Builtin, "Unit".into())
            }
            EventFormat::Map if data.is_empty() => {
                ("@empty_map".into(), Kind::Builtin, "AmountMap".into())
            }
            EventFormat::Map => (
                format!("@$event_{name}"),
                Kind::Construct,
                format!("$event_{name}"),
            ),
            EventFormat::Vec if data.is_empty() => {
                ("@empty_vec$Val".into(), Kind::Builtin, "Vec<Val>".into())
            }
            EventFormat::Vec => {
                let fields = event.fields[event.topics..]
                    .iter()
                    .map(|(_, t)| t.as_str())
                    .collect::<Vec<_>>();
                (
                    "@tuple".into(),
                    Kind::Construct,
                    format!("Tuple<{}>", fields.join(",")),
                )
            }
        };
        let mut payload = Expr {
            op,
            args: data,
            at,
            info: None,
        };
        mark(&mut payload, kind, &ty);
        args.push(payload);
        Ok(())
    }
    fn stmt(&mut self, s: &mut Stmt, f: &Func) -> Result<()> {
        let n = &s.name;
        let a = &mut s.args;
        let at = s.at;
        match s.op.as_str() {
            "let" => {
                let t = self.expr(&mut a[0])?;
                if reserved(n)
                    || self.locals.insert(n.clone(), t).is_some()
                    || self.c.storage.contains_key(n)
                {
                    return Err((at, "duplicate binding".into()));
                }
            }
            "do" => self.typed(&mut a[0], "void")?,
            "return" => self.typed(&mut a[0], &f.output)?,
            "write" => {
                let (value, key) = a.split_last_mut().unwrap();
                let t = self.key(n, key, at)?;
                self.typed(value, &t)?;
                self.effects.insert(format!("write:{n}"));
            }
            "delete" => {
                self.key(n, a, at)?;
                self.effects.insert(format!("delete:{n}"));
            }
            "extend" => {
                let count = a.len() - 2;
                let (key, ttl) = a.split_at_mut(count);
                if n != "instance" || !key.is_empty() {
                    self.key(n, key, at)?;
                }
                for arg in ttl {
                    self.typed(arg, "u32")?
                }
                self.effects.insert(format!("ttl:{n}"));
            }
            "emit" => {
                if n.is_empty() {
                    for arg in a {
                        self.expr(arg)?;
                    }
                } else {
                    self.event(n, a, at)?;
                }
                self.effects.insert("emit".into());
            }
            "check" => {
                self.typed(&mut a[0], "bool")?;
                self.error(n, at)?;
            }
            "auth" => {
                self.typed(&mut a[0], "Address")?;
                for arg in &mut a[1..] {
                    self.expr(arg)?;
                    if arg.info.as_ref().unwrap().kind != Kind::Value
                        || !(f.params.iter().any(|(n, _)| n == &arg.op)
                            || arg.op.as_bytes()[0].is_ascii_digit())
                    {
                        return Err((arg.at, "scope requires parameters or literals".into()));
                    }
                }
                self.effects.insert(
                    if n == "scoped" {
                        "auth:scoped"
                    } else {
                        "auth:full"
                    }
                    .into(),
                );
            }
            _ => return Err((at, "unknown statement".into())),
        }
        Ok(())
    }
}

pub fn byte_length(t: &str) -> Option<u32> {
    let raw = t.strip_prefix("Bytes")?;
    let len = raw.parse::<u32>().ok()?;
    (raw == len.to_string()).then_some(len)
}
pub fn map_types(t: &str) -> Option<(&str, &str)> {
    Some(match t {
        "AmountMap" => ("Address", "i128"),
        "IndexMap" => ("u32", "i128"),
        "WeightMap" => ("u32", "u64"),
        "BoolMap" => ("u32", "bool"),
        "AddressListMap" => ("u32", "Vec<Address>"),
        "StringMap" => ("Symbol", "String"),
        _ => t.strip_prefix("Map<")?.strip_suffix('>')?.split_once(',')?,
    })
}
pub fn element(t: &str) -> Option<&str> {
    t.strip_prefix("Vec<")?.strip_suffix('>')
}
fn reserved(n: &str) -> bool {
    matches!(
        n,
        "true"
            | "false"
            | "self"
            | "unit"
            | "no_id"
            | "ledger_timestamp"
            | "network_id"
            | "ledger_sequence"
            | "max_live_until_ledger"
    )
}
fn option_element(c: &Contract, t: &str) -> bool {
    matches!(t, "Address" | "u32" | "i128" | "Symbol" | "String" | "bool")
        || c.records.contains_key(t)
        || byte_length(t).is_some()
        || element(t).is_some_and(|item| element(item).is_none() && valid_type(c, item))
}
fn valid_type(c: &Contract, t: &str) -> bool {
    let valid_element = |t: &str| {
        let t = element(t)
            .map(|inner| element(inner).unwrap_or(inner))
            .or_else(|| {
                let inner = t.strip_prefix("Option<")?.strip_suffix('>')?;
                Some(element(inner).unwrap_or(inner))
            })
            .unwrap_or(t);
        matches!(
            t,
            "u32"
                | "bool"
                | "Address"
                | "Symbol"
                | "String"
                | "i128"
                | "MuxedAddress"
                | "OptionalId"
                | "u64"
                | "Unit"
                | "i32"
                | "u256"
                | "i256"
                | "i64"
                | "u128"
                | "BoolMap"
                | "Bytes"
                | "Val"
                | "Pair"
                | "AmountMap"
                | "IndexMap"
                | "WeightMap"
                | "AddressListMap"
                | "StringMap"
                | "AddressAmount"
        ) || byte_length(t).is_some()
            || c.records.contains_key(t)
            || c.enums.contains_key(t)
            || c.schemas.contains_key(t)
    };
    match t.strip_prefix("Tuple<").and_then(|s| s.strip_suffix('>')) {
        Some(fields) => fields.split(',').all(valid_element),
        None if t.starts_with("Map<") => map_types(t).is_some_and(|(k, v)| {
            k != "Unit" && v != "Unit" && valid_element(k) && valid_element(v)
        }),
        None => valid_element(t),
    }
}
pub fn check(mut c: Contract) -> Result<Typed> {
    if c.enums.contains_key("Outcome")
        || c.records.contains_key("Outcome")
        || c.schemas.contains_key("Outcome")
    {
        return Err((0, "reserved type Outcome".into()));
    }
    if !c.interfaces.is_empty() {
        c.enums.insert(
            "Outcome".into(),
            ["Ok", "ContractError", "InvokeError", "DecodeError"]
                .map(String::from)
                .into(),
        );
    }
    for (name, event) in &c.events {
        if c.records.contains_key(name)
            || c.enums.contains_key(name)
            || c.schemas.contains_key(name)
            || name == "Error"
            || event.fields.iter().any(|(_, ty)| !valid_type(&c, ty))
        {
            return Err((
                event.at,
                format!("invalid or conflicting event declaration `{name}`"),
            ));
        }
        if event.format == EventFormat::Map && event.fields.len() > event.topics {
            c.records.insert(
                format!("$event_{name}"),
                event.fields[event.topics..].to_vec(),
            );
        }
    }
    let valid = |t: &str| valid_type(&c, t);
    for schema in c.schemas.values() {
        if schema.types().iter().any(|t| !valid(t)) {
            return Err((0, "invalid ABI schema field type".into()));
        }
    }
    let mut graph = Map::new();
    for (n, st) in &c.storage {
        let key = st.key.strip_prefix('#').unwrap_or(&st.key);
        if reserved(n)
            || !valid(&st.ty)
            || st.indices.iter().any(|t| !valid(t))
            || key.len() > 32
            || !key.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'_')
        {
            return Err((st.at, "invalid storage declaration".into()));
        }
    }
    for fields in c.records.values() {
        if fields.iter().any(|(_, t)| !valid(t)) {
            return Err((0, "unknown record field type".into()));
        }
    }
    for f in c.interfaces.values() {
        if f.params.len() > 32
            || f.params.iter().any(|(_, t)| !valid(t))
            || f.output != "void" && !valid(&f.output)
        {
            return Err((f.at, "invalid interface signature".into()));
        }
    }
    let mut bodies = vec![];
    for f in &c.functions {
        if f.params.len() > 32 || f.name == "memory" || c.records.contains_key(&f.name) {
            return Err((
                f.at,
                "function conflicts with ABI or exceeds 32 arguments".into(),
            ));
        }
        if f.name == "__check_auth"
            && (!f.public
                || f.params.len() != 3
                || f.params[0].1 != "Bytes32"
                || !(f.params[2].1 == "Vec<Val>"
                    || c.has_auth_context && f.params[2].1 == "Vec<Context>")
                || f.output != "void")
        {
            return Err((
                f.at,
                "invalid custom account authentication signature".into(),
            ));
        }
        if f.params
            .iter()
            .any(|(n, t)| reserved(n) || !valid(t) || c.storage.contains_key(n))
            || f.output != "void" && !valid(&f.output)
        {
            return Err((f.at, "invalid signature or shadowed storage".into()));
        }
        let mut checker = Checker {
            c: &c,
            locals: f.params.iter().cloned().collect(),
            effects: Set::new(),
            calls: Set::new(),
        };
        let mut body = f.body.clone();
        let mut done = false;
        for s in &mut body {
            if done {
                return Err((s.at, "unreachable statement".into()));
            }
            checker.stmt(s, f)?;
            done = s.op == "return";
        }
        if !done && f.output != "void" {
            return Err((f.at, "missing return".into()));
        }
        graph.insert(f.name.clone(), (checker.effects, checker.calls));
        bodies.push(body);
    }
    let mut effects: Map<String, Set<String>> = Map::new();
    let mut order = vec![];
    while !graph.is_empty() {
        let Some(name) = graph
            .iter()
            .find(|(_, (_, calls))| calls.iter().all(|n| effects.contains_key(n)))
            .map(|(n, _)| n.clone())
        else {
            return Err((
                0,
                format!(
                    "recursive call cycle involving {}",
                    graph.keys().cloned().collect::<Vec<_>>().join(", ")
                ),
            ));
        };
        let (mut all, calls) = graph.remove(&name).unwrap();
        for n in calls {
            all.extend(effects[&n].iter().cloned())
        }
        order.push(name.clone());
        effects.insert(name, all);
    }
    for (f, body) in c.functions.iter_mut().zip(bodies) {
        if f.view
            && effects[&f.name]
                .iter()
                .any(|s| !matches!(s.split(':').next(), Some("read" | "fail" | "trap")))
        {
            return Err((f.at, "effect forbidden in view".into()));
        }
        f.body = body;
    }
    Ok(Typed {
        contract: c,
        order,
        effects,
    })
}
