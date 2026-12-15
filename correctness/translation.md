# Checking WASM against the entry model

`soro build --prove-translation` requires a Lean proof before writing WASM.
It emits a sibling `.wasm.lean` certificate and fails if the program is
outside coverage. The claim depends on the certificate family. Replaying
a certificate is not by itself a proof of checked-IR-to-WASM preservation.
`soro verify` checks the same fragment alongside the contract proofs, but
allows programs outside coverage and reports `not established` for them.
There are separate checkers for [arithmetic expressions](#what-lean-establishes-for-expressions)
and [host operations](#what-lean-establishes-for-host-operations).

Protocol 30 is the default. The pure `u32` expression, `i32` arithmetic
and bounded `repeat` checkers also accept `--protocol 28`. Pass the same
target to `build` and `check-translation`. Lean checks the target in the
environment metadata, including the zero pre-release field. The protocol
28 proofs use the same integer and tag semantics and require no host
imports. They do not change the installed host or the logical model used
for contract proofs. The separate raw arithmetic interpreter, wide,
collection and effect checkers remain specific to protocol 30.

The unsigned expression checker works from checked IR. It covers one
public entry and private helpers with two `u32` parameters and a `u32`
result each. Bodies consist of a single return expression with parameters,
constants, `+`, `-`, `*`, `/`, `%`, private calls and `if` expressions
testing two such expressions with `==`, `!=`, `<`, `>`, `<=` or `>=`.
The checker excludes modules, storage, events, error declarations and
documentation metadata. Names must be Soroban symbols. For example:

```text
contract Distance {
    fn diff(x: u32, y: u32) -> u32 { return x - y }
    pub fn distance(a: u32, b: u32) -> u32 {
        return if a >= b { diff(a, b) } else { diff(b, a) }
    }
}
```

For these two exact sources (ignoring surrounding whitespace), `soro verify`
also has a separate template screen and uses a raw byte interpreter:

```text
contract Arithmetic { pub fn calc(a: u32, b: u32) -> u32 { return a + b } }
contract Arithmetic { pub fn calc(a: u32, b: u32) -> u32 { return a - b } }
```

## Reproduce and replay

With Lean 4.36.0, Python 3 and Rust on `PATH`, run from the repository root:

```sh
cargo build --locked
mkdir -p target/calc
echo 'contract Arithmetic { pub fn calc(a: u32, b: u32) -> u32 { return a + b } }' > target/calc/main.soro
target/debug/soro build target/calc/main.soro --prove-translation --out target/calc/add.wasm
target/debug/soro check-translation target/calc/main.soro --artifact target/calc/add.wasm
lean -DwarningAsError=true target/calc/add.wasm.lean
target/debug/soro verify target/calc/main.soro --artifact target/calc/add.wasm
hash=$(sha256sum target/calc/add.wasm | cut -d' ' -f1)
lean -DwarningAsError=true "target/verification/Arithmetic/calc-$hash.lean"
```

`check-translation` reads the supplied WASM and its sibling `.wasm.lean`
file, or a file selected with `--certificate`. It parses and checks the
source and reconstructs the certificate without running the WASM backend.
It requires an exact match before sending the reconstructed text to Lean.
Use the same checker revision and source bytes, including whitespace.
The header records SHA-256 digests of the root source, shared Lean model
and WASM. The full model binds the meanings of expanded imports.

Both `lean` commands replay self-contained certificates without running Soro.
For independent review, compare `ExprCertificate.wasm`, `HostCertificate.wasm`
`SignedCertificate.wasm`, `WideCertificate.wasm` or `CalcCertificate.bytes` with the file (e.g.
`python3 -c 'print(list(open("target/calc/add.wasm","rb").read()))'`), check
the operation and entry definition, and compare the semantics and theorem
statements with the sources below. A filename alone authenticates nothing.
`cargo test --locked --test lean arithmetic_certificates -- --ignored` checks
both operations and tries to replay certificates with tampered bytes.

In `target/verification/Arithmetic/report.json`, `proof` describes the contract
claims. `artifacts.logical_model_agreement` describes the fragment claim;
`artifacts.certificate` names the file on success. `artifact` and `deployment`
under `artifacts` record separate identity checks. `--quick` only runs the
template screen for the two exact sources. A missing or failed proof for a recognized program
fails full verification. `soro build` does not require a proof.

### Checking a module's interface

`soro check-interface FILE.soro --artifact FILE.wasm` checks a supplied
protocol-30 module without lowering instructions or rebuilding its WASM.
It validates WASM, checks the arities of all source functions, compares the
complete ordered export directory and both section-aligned custom sections,
and uploads the supplied bytes to the pinned host to resolve imports.
Its JSON output includes the artifact digest, source arities, public
function names and indices relative to the first local function, and
expected metadata bytes. The checker shares the compiler's XDR schema
encoder. Correct extraction and encoding of that schema remain assumptions.

The aggregate records this check even for programs outside proof coverage.
An implementation change that preserves the interface can pass this check.
It does not count as artifact identity, structural translation replay,
agreement with a logical model or decoded-execution preservation.

### Complete public directories

The protocol-30 certificates for `openzeppelin/upgradeable/lazy_v1` and
`lazy_v2` combine the 13 shared access-control proofs below, the
manager-authorized upgrade, and both score operations. V1 also includes
the constructor. `openzeppelin/confidential/allowlist_policy` combines the
same 13 access-control proofs with `allowed`, `is_authorized`, `allow`,
`disallow` and the singleton manager constructor. The 17 exports of
`openzeppelin/confidential/auditor` combine those 13 shared proofs with
the singleton manager constructor, `get_key`, `register_key` and
`rotate_key`. The 25 exports of `openzeppelin/rwa/compliance_transfer_allow`
include the shared access-control functions and manager constructor, name,
controller accessors, all three account hooks, the membership query and
four single-user and batch operations. The 18 exports of
`openzeppelin/sac_admin_wrapper/sac_admin_wrapper` include the 13 shared
functions, the constructor and all four asset calls. Each module's proofs
use the same embedded bytes and metadata.
`CompleteViews.exhaustive` checks that the decoded public function names
and the proof registry cover each other. `AdminView.interfaceBound` binds
their order, indices and arities. The separate memory export is checked
by the module parser. A new sibling function requires its own proof.

`build --prove-translation` bundles the library definitions, model,
checked tables and proofs into one Lean file. `check-translation` reconstructs
it from the checked source and supplied WASM without instruction lowering.
The aggregate additionally assembles a fresh proof from the checkout and
audits the termination, source and composition theorems for every
registered export of each complete module.
The result is a family of entry theorems under their documented host laws,
not a verification of arbitrary future code installed by an upgrade.

### Checking shared exports separately

After `cargo build --locked`, run `python3 lean/views.py` to check the
`get_admin`, `get_role_admin`, `has_role`, `get_role_member_count`,
`get_existing_roles`, `get_role_member`, `set_role_admin`, `renounce_admin`,
`transfer_admin_role`, `accept_admin_transfer`, `grant_role`, `revoke_role` and
`renounce_role` exports in each
[listed contract](../lean/admin-views.txt).
To replay a supplied module, add `--source examples/openzeppelin/rwa/compliance_max_balance.soro`
and `--artifact FILE.wasm`. The command compares the supplied bytes to a normal
protocol-30 build. It runs `check-interface` on the supplied bytes.
`AdminView.interfaceBound` also checks the metadata and complete function
directory in Lean against the source-derived projection.

`emit-lean --checked-export get_admin` projects a single typed entry.
`AdminView.agrees` compares the reviewed optional address read with the
generated entry model. `ExportSlice` resolves the export index, type and
body in the full module. `CheckedView` checks the four import bindings
and executes the decoded instructions, including the absent branch and
the address tag check. The proof assumes faithful vector construction,
tagged addresses and a stable typed read: the presence test observes the
logical cell once and a hit supplies the cached value to the fetch.

`RoleView.agrees` connects the checked indexed read to the entry model.
`IndexedImage` resolves the private helper called at all three key-building
sites. `IndexedFrames` runs the caller with a local dispatch slot; the
slot executes the decoded helper against the current memory, passing its
updated memory to the host. `WasmKeyMemory.checked` proves the helper
stores the key symbol followed by the role, and requests a vector of the
two words. This assumes the vector import reads the indicated slice in
order, and the symbol handles are faithful 64-bit words. Both immediate
and object symbols are supported.

`CheckedRole.Laws` distinguishes the initial presence check from the
later typed read. Only a hit requests renewal (threshold 1,537,920,
target 1,555,200). Both paths perform a fresh read unless a host operation
fails. The host models those two observations separately, caching only
the final value for the fetch. Renewal may fail and stop the computation.

`RankView.agrees` checks the two-index `has_role` entry. `RankFrames`
handles two key builders: three pushes onto an empty vector, or a local
function storing three 64-bit words in linear memory. `RankImage` resolves
the actual import or private function index and checks all occurrences in
the caller. The storage key is `[HasRole, account, role]`. The separate
presence and final read observations follow the same renewal rule as
`get_role_admin`. Missing membership returns void (word 2); rank zero
returns a tagged `u32` (word 4). `CheckedRank.present_not_void` proves
that every valid rank has an encoding distinct from void. The result
adapter checks the integer range before encoding, reporting a decode
failure for an out-of-range model value.

`CheckedRank.Laws` is scoped to the queried account and role. It assumes
faithful 64-bit address and symbol encodings, immutable vector operations
and the modeled persistent storage and renewal effects. For the private
helper, the vector import reads three consecutive words from the updated
memory. The final presence query observes the typed result once and
caches it for the fetch, independently of the earlier presence test.

`CountView.agrees` checks `get_role_member_count`, including the `read_or`
fallback. A missing cell returns tagged zero (word 4). A malformed linked
cell fails decoding. `CountImage` initializes memory from the decoded
active data segment and checks the 17 bytes at the caller's symbol pointer
against `RoleAccountsCount`. The helper's two stores must fit in the page
and start after the literal. `CheckedCount.preserved` proves those bytes
remain unchanged through repeated key construction, including on the path
that renews the cell before reading it again.

`CheckedCount.Laws` assumes that `b.j` returns the symbol for those bytes,
`v.g` returns the vector `[RoleAccountsCount, role]` for the two stored
words, and neither import modifies memory. The proof uses a tagged role
argument and the same staged storage and renewal assumptions as `has_role`.

`GroupView.agrees` checks `get_existing_roles`. The logical storage
location is `#ExistingRoles`; the WASM key is a one-element vector
containing the symbol `ExistingRoles`. `GroupImage` checks the literal
at its decoded offset, including offset zero. `GroupFrames` executes the
empty-vector call on a miss and the vector tag guard on a hit. The host
laws assume immutable symbol and vector operations, faithful vector
encodings, and a typed final read. The linked source decoder checks each
element is a symbol; the WASM guard alone checks only the vector tag.

`MemberView.agrees` checks `get_role_member` for a symbol and every
`u32` index. The source table fixes the record declaration, constructor
arguments, required read, error name and number, renewal and returned
local. `MemberView.fields` checks the logical record representation.
`MemberFrames` executes the two map insertions (role first, then index),
the long-symbol import and the private helper for `[RoleAccounts, record]`.
The 12-byte symbol shares a prefix with `RoleAccountsCount`; both its
length and its bytes are checked. The helper must preserve those bytes.

On a miss the decoded caller requests contract error 2002
(`IndexOutOfBounds`) and cannot reach renewal. On a hit it validates the
address tag, reconstructs the same key, requests renewal, and returns the
saved address only if renewal succeeds. `CheckedMember.Laws` assumes
faithful argument and address encodings, immutable map operations with
canonical field ordering (index before role), symbol and vector imports,
and a stable typed read shared by the presence query and fetch. It relates
the failure import to the source error and renewal to the modeled storage
effect. The generated proof checks that the source error stops execution.

### Shared administrator authorization

The same replay checks `only_admin` through the first local call in
`set_role_admin`, `transfer_admin_role` and `renounce_admin`. For these
three exports `--checked-export` includes a `CheckedAdmin.Prefix`, containing
the caller signature, destination, private target and full helper table.
`OnlyAdmin.sourceCall` checks the entry scope, helper and remaining source
statements together against the generated entry. The helper reads the
instance `#Admin` cell. Absence raises `AdminNotSet` (2001); a present
address must authorize the caller's original argument vector before the
helper returns it. The local call does not start a new authorization scope.

`AdminImage` resolves the local index in each caller, checks all helper
instructions and import bindings, and checks that all three callers use
the same private function. `OnlyAdmin.through` proves the decoded argument
guards, private call and assignment of the result for any continuation
and remaining instruction budget. It uses the address-read laws from
`get_admin` and assumes that `x.5` raises the modeled contract error and
`a.0` implements the modeled unscoped authorization. The source model
supplies the credential and authorization effects, including rejection.
`OnlyAdmin.rejected` proves that a failed read or authorization yields
the same error and attempted state as the source entry regardless of the
remaining code, including any observations made before rollback.

`OnlyAdmin.composeSuffix` states the remaining obligation explicitly:
the resumed WASM computation must agree with the corresponding source
statements after authorization.

### Transferring administration

`TransferView.composed` joins authorization, dispatch, both decoded private
frames and the event to the checked `transfer_admin_role` entry. The checked
table records expression kinds, operators, types and arities in evaluation
order, both local definitions, storage, record layouts and error codes.
`TransferLocals` resolves local calls by index and checks the complete bodies,
import slots and pending-key bytes. The subtraction marker executes the
decoded checked `u32` helper, including its underflow trap.

A zero deadline requires a pending record (error 2200) and matching address
(error 2202) before deletion. Otherwise the maximum ledger is checked first;
only if it passes is the sequence read. Both bounds are inclusive (error
2201). A second sequence read supplies the subtraction operand. Success
writes temporary storage and uses the difference for both renewal arguments.
Only successful branches emit `admin_transfer_initiated` with the old
administrator. Equality covers errors and attempted state before rollback.

`CheckedTransfer.Laws` assumes typed storage reads, object tags and comparison
(zero exactly for equal addresses), symbol decoding, vector and map operations,
and modeled write, renewal and event effects. The event map is inserted in
constructor order and serialized in canonical key order. Ledger values must
fit `u32` only on reached reads after successful authorization; cancellation
requires neither ledger bound. These laws do not establish production host
behavior, resource sufficiency or preservation of sibling exports.

### Accepting a transfer

`AcceptView.finishes` checks the decoded `accept_admin_transfer` request
tree. `RequiredRead.runs` handles the two mandatory reads with separate
local slots, storage classes, tags and missing-value errors. The frame
checks the inclusive deadline, requests authorization from the pending
address, deletes the pending record, writes the administrator and emits
the event with the previous administrator. The checker validates all four
long symbols against the data segment.

`AcceptView.agrees` checks the typed entry against a reviewed table and
proves its evaluator agrees with the generated source model. Missing
administrator and pending records fail with 2001 and 2200 respectively.
The deadline itself is valid; a later ledger fails with 2203 before
authorization. `AcceptView.composed` equates the result and attempted
state, including failures, with execution of the supplied function bytes.
The sequence and deadline need to fit `u32` only after both reads succeed.

`CheckedAccept.Laws` models a presence probe and its following fetch as
one typed read. A hit caches the fetched value until the fetch consumes it;
the two reads have distinct cache entries. The host must implement the
specified address and record tags, field lookups, symbol and container
operations, ledger read, error codes, unscoped authorization, storage
updates and event effects. The proof does not assume successful authorization
or successful writes.

### Removing role members

`RevokeView.composed` and `RenounceRoleView.composed` compare the result
and attempted state of the decoded calls with the corresponding entry
models. Both callers must reach the same private removal function.
`renounce_role` authenticates the member. `revoke_role` authenticates
the caller and checks delegation before falling back to the administrator.
A successful delegation skips the administrator read. `RevokeView.siblings`
uses the decoded `has_role`, `get_role_admin` and `get_existing_roles`
functions without resetting the outer authorization scope.

Missing membership and an empty count fail with 2007 and 2008. After
checked subtraction, removal of a non-tail member requires reading the
tail address, replacing the destination and updating the reverse rank.
Both paths delete the tail and old rank, write the count, and, on reaching
zero, remove the first matching group without reordering the rest. A
missing group skips that write. The final event identifies the role,
account and caller. The checked tables include both private helpers,
typed call arguments, record fields, storage declarations and errors.

`RemovalImage` checks the nested calls, including both rank-key layouts,
and the literal bytes and scratch addresses. The memory abstraction uses
a fresh buffer for each vector helper: it overwrites the entire slice
before the import reads it, above the live literals. `RemovalRuntime.Laws`
and `RevokeView.ReadLaws` assume the stated logical import behavior,
including scoped authorization, stable typed fetches, address comparison,
canonical maps, vector search and removal, writes, errors and events.
The host must supply faithful handles for this invocation. `Covers` requires
the argument names and any reached manager or moved address to round-trip
through the invocation's representatives. This avoids requiring an
injection from all strings into 64-bit words. `Bounds` constrains only
successfully reached rank and count reads and the group length to `u32`.
The proofs do not establish that a production VM implements the host laws.

### Granting a role

`GrantView.composed` compares `grant_role` with decoded execution, including
the state attempted before rollback. The caller uses the same authorization
function as `revoke_role`. A present rank skips the size read and all writes.
An absent rank starts a new group only for a zero or missing count. The
existing group list must have fewer than 256 entries before the append.
The member and reverse rank are written **before** checked addition, so
overflow preserves both attempted writes but skips the size update and event.

`GrantImage` resolves the caller, private grant, append and group functions.
It checks the `role_granted` literal below the shared scratch buffers and
supports both rank-key builders with either inline addition or a decoded
checked-add helper. `GrantRuntime.Laws` extends the removal assumptions with
vector length, append, the group-limit error and grant event behavior.
Event arguments use invocation-local representatives. `GrantView.Bounds`
requires representable arguments and bounds only for reads that succeed
along the executed path. Arithmetic traps in the append frame correspond
to overflow after typed count decoding; authorization retains its own traps.
These selected-export proofs do not validate unrelated exports or derive
the complete module metadata from checked IR.

### Returning a string literal

The seven compliance modules with a constant `name` export share a
nullary string-return proof. `LiteralExport.decoded` checks the import,
packed offset and length, and the exact UTF-8 slice of the active data
segment. `LiteralView` compares the typed literal with the generated
entry and assumes the host creates a string representing that slice.
The decoded body makes one host request with no intervening memory write.

### Required controller addresses

`get_compliance_address` reads a persistent controller indexed by the
token address. The presence request performs the logical read, caching a
successful result for the fetch. Absence raises `ComplianceNotSet` (398)
before renewal. On a hit the decoded pair helper builds the key again
and the host renews the entry with threshold 501120 and target 518400
before the function returns the saved address. `RenewRequired` checks
that scratch writes preserve the `Compliance` literal between requests.
The source table distinguishes local storage from imported country
policy storage. Both implementations use the same host laws.

`is_country_allowed` and `is_country_restricted` use a three-word key.
The decoder checks the literal (`AllowedCountry` or `RestrictedCountry`),
token address and packed `u32` country in that order. On a hit, the
caller constructs the key again and requests renewal before returning
the saved presence bit. The helper proof checks all three memory writes
and preservation of the literal between calls. A miss skips renewal.

CountryAllow and CountryRestrict authorize the manager before changing
membership. Single changes construct a singleton vector. Both entry
forms execute the same private fold, with a packed index and a length
below `2^32`. The loop proof covers empty vectors and repeated values,
and checks the `u32` tag on every fetched element. It assumes the host
returns the vector's length and elements in order. Each callback runs
the decoded membership query without replacing the caller's scope.
It writes or deletes the key and emits the country event only when
membership changes. A repeated addition can still renew a present key.

`RelationCode.sound` checks the private country-code decoder separately.
It follows nested union branches, checking direct and object comparisons,
the bytes of long case names, and the arity and payload guards for each
case. `Custom` reads a symbol before the numeric country.

`RelationView` uses the private function index from checked IR. Its
reviewed table includes the three union declarations, nested matches,
payload bindings and return expressions. For every logical relation it
checks the vector encoding and agrees with the generated source function.
The decoded result is the packed country code under `RelationValues.Laws`:
vector reads expose the specified lengths, tags and elements; long labels
produce boxed symbols; and object comparison returns zero exactly for
equal names. Direct comparisons use immediate symbol encodings. A custom
label needs only a valid symbol tag because its contents are discarded.
The `u32` bound applies to the selected payload, not to arbitrary integers
in the logical model. These laws describe successful reads, not a proof
that a registry returns well-formed objects. This private result gives
no public-hook coverage.

`LookupView` checks the registry fold callback against its own private
index and the indices of its three callees. The accumulator's mode is
fixed by the module. Only the matching membership call is linked to a
public query; dispatching the opposite marker is invalid. The proof
executes the country decoder even when `found` is already true. In that
case it needs no membership read or renewal law. Otherwise it invokes
the decoded query without entering a new public scope. Rebuilding the
accumulator inserts token, mode and result in that order. The host laws
relate these map operations to the logical record, whose serialized
fields are ordered by key.

`RegistryFoldView` starts at the accumulator construction in the private
receive function. It checks the decoded suffix through the function end,
including both policy checks. Given a token, the module's mode and a
registry vector in the corresponding locals, it executes the three map
inserts, reads the length and runs the indexed fold. For every length
below `2^32`, the packed index increases without wrapping, and the empty
vector goes directly to the policy check. An allow policy rejects a miss
with error 386; a restrict policy rejects a hit with error 387.

The termination claim requires the length reply to encode the specified
length. Composition also assumes faithful vector and record operations,
the callback laws for each entry and either accumulator bit, and a host
failure that raises the indicated contract error. The checked source
table covers the complete receive function, including its registry read,
renewal and external call.

`ReceiveView` joins the decoded prefix to this fold on the same private
function and module bytes. It executes the two-word key helper for the
required read and again for renewal. Absence raises error 396. On a hit,
the call uses the fetched registry address, the checked 24-byte method
name `get_country_data_entries` and a vector containing just the recipient.
The two intervening local instructions copy the returned handle to the
fold's vector slot. The suffix uses the original token and policy mode;
it does not read temporary locals from the prefix.

The storage host models one logical read by caching the address between
the presence test and fetch. The call host agrees with ordinary dispatch,
including child errors, observations and world updates. Only successful
replies require a bounded length, the corresponding execution fuel and
typed registry data. The equality compares the result and state before
rollback. It does not verify the external registry implementation.

For `on_created`, `CreatedView` checks the public body and the private
receive index from the same checked projection. The entry scope includes
the snapshot, signed amount and token. The amount is range checked but
does not influence the decision. The decoded hook checks the ABI tags,
reads the recipient address and passes the module's policy flag to the
verified receive body. A successful call discards the private result
and returns the void word. The host must provide the address field of
the represented snapshot and satisfy the receive laws after entry.

`CountryTransferView` checks `on_transfer` and its private transfer-kind
match. All four variants read the recipient field before dispatch. The
helper compares immediate symbols directly and uses `obj_cmp` for boxed
tags. A delegated transfer also checks the address payload. Standard and
delegated transfers call the verified receive function. Forced and recovery
transfers return without a registry read, so the agreement theorem requires
no registry-call laws for those variants.

Both country modules require all 26 public exports, including the
constructor, in the decoded directory. The certificate checks the
private relation decoder, lookup, fold and receive proofs against the
same bytes as the public hooks. Independent replay reconstructs these
proofs from the original source and supplied artifact. A policy-bit
change at the transfer call preserves the interface but invalidates the
execution proof even when the certificate bytes and digest are rebound.

InitialLockupPeriod's `get_lockup_period` checks the 12-byte `LockupPeriod`
literal and the pair helper that combines it with the token address.
Presence triggers renewal before the second probe. The getter returns
packed `u32` zero on absence and checks the full low word of a stored
value. Nested reads preserve the caller's scope. `set_lockup_period`
checks the packed period and both addresses, then executes the manager
check before writing. The event carries the token as its second topic and
the same period as the sole field of `LockupPeriodSet`.

`get_locked_details` builds a three-word key from `LockedDetails`, the
token and the wallet. Scratch writes preserve both the storage literal
and the `total_locked` field name. On absence the decoded private
`empty_details` function inserts signed zero, then an empty locks vector.
On a hit the getter checks the map tag. The host relation supplies the
representation of a stored record; the getter does not iterate its locks.

The lock sum's room check subtracts the running total from `2^127−1`.
That maximum cannot be an immediate signed value. The decoded subtraction
helper therefore exits its fast block at the first tag check. The proof
follows the branch into widening, signed subtraction and checked narrowing.
For arbitrary pairs, `LockMath.subtract_eq` also checks the immediate path.
It proves that signed shifts recover the two payloads and that shifting the
difference left and back preserves it exactly when it fits in 56 signed
bits. Otherwise execution falls through to the same widened subtraction.
The result encoding assumes canonical immediate words for small integers.
The private `sum` proof reads the signed `amount` field, rejects negative
values with error 390, compares the amount to the checked room with error
391, and checks the final addition. It relates each invocation to `f_sum`
for every typed total, amount and packed index. A separate proof starts at the decoded
fold setup, follows the block and loop labels, and returns the accumulator
to the caller. For lengths below `2^32` it proves that the packed index
does not wrap and relates the result to the indexed logical fold, including
the empty case and failures during an iteration.

`preset_locks` checks the manager before querying preset completion.
It rejects a closed preset with error 395 and a vector longer than 512
with error 389. A successful fold writes `total_locked` and the original
lock vector under the token and wallet key. The event follows the write,
with the token before the wallet and the same sum in its payload.

The private `expired` callback projects `release_ledger` and checks its
packed `u32` tag. Equality with the current ledger counts as expired.
Only the expired branch calls `sum`; the other branch returns the incoming
accumulator. The ledger import supplies the packed current sequence.

MaxBalance's `get_max_balance` checks the ten bytes of `MaxBalance` at
the start of the module name. The lookup proof uses the reviewed key's
byte length for both probes, the conditional renewal and the separation
between the literal and the pair helper's scratch buffer.
`set_max_balance` authenticates the manager before comparing the signed
amount against zero. Negative inputs fail with error 390. A successful
call stores the limit and emits `max_balance_set` with the token and
the `max` field. The reviewed setter mode ties the function name, storage
key, topic, record and field to the same decoded instructions.

`get_id_balance` uses the immediate symbol `IdBalance`, followed by the
token and identity addresses. The proof runs the decoded three-word
helper from arbitrary scratch memory, including when rebuilding the
key for renewal and the final read. Missing holdings return signed zero.
The nested theorem leaves the caller's entry scope intact; the public
theorem sets the two-address scope before reading.

`preset_id_balance` authenticates the operator before calling the private
`preset` function. The decoded helper rejects a negative balance with
error 390 before querying preset completion. On a completed preset it
fails with error 395. Otherwise it writes the identity holding and then
emits `id_balance_preset` with token and identity in that order. The
completion query runs under the caller's scope, including on renewal.

`batch_preset_id_balances` checks manager authorization before comparing
the packed vector lengths. A mismatch returns error 397 before building
the accumulator. For equal lengths below `2^32`, the decoded loop reads
each identity, projects the token and balances from the accumulator, and
reads the balance at the same index. The callback executes the private
`preset` body and returns the accumulator. The fold preserves order and
duplicates. Its termination proof uses the supplied identity length for
the repeated length request and proves the packed index cannot wrap.

MaxBalance's private `registry` helper runs the controller getter under
the hook's scope, requests authorization and checks the signed amount
before reading `Registry`. It returns error 390 for a negative amount
and 396 for missing storage. A successful read validates the address and
rebuilds the key for renewal. Both hook projections identify the same
private body. This helper alone gives no public export credit.

For `on_destroyed`, the registry call precedes projection of the source
account address. The proof checks the `stored_identity` literal, the
single argument vector and the returned address tag. The private debit
reads that identity's holding, rejects an excessive debit with error 392
and otherwise builds the three-word key before subtracting. The decoded
widening and narrowing helpers check signed limbs; a failed narrowing
prevents the write. The signed holding bound applies only after a
successful reached read. The hook and nested calls share the hook scope.

`on_created` resolves the recipient's stored identity and calls `credit`
with exemption disabled. The proof checks the two limbs of the signed
maximum, the checked subtraction that computes remaining room, error 391,
and the checked addition. It proves both branches of the private credit:
exempt calls skip the maximum read, while ordinary calls reject an excess
with error 393. Only successful checks reach the holdings write. A range
bound on the maximum is needed only for a successful, reached read.

For `on_transfer`, the checked source table distinguishes the attempted
source lookup from the ordinary destination lookup. The private `recovered`
proof checks both method literals and executes the decoded option test.
An absent recovery wallet selects the original account; a present address
selects the replacement. Both paths call `stored_identity` and validate its
address result. The public caller resolves the destination first. A
successful source lookup bypasses recovery, while a host error word selects
the fallback. The attempted-call law relates that word to a recoverable
failure; unreadable replies and aborts remain failures. An `obj_cmp`
result of zero skips both balance changes, even for distinct handles
representing the same address.

The private `move_balance` proof executes the debit before reading the
transfer kind. It checks the variant length and the delegated address
payload. Standard and Delegated transfers take the ordinary credit path;
Forced and Recovery skip only the limit lookup. Credit bounds apply to
the state after a successful debit, so a failed debit cannot require a
destination balance read.

SupplyLimit's `get_supply_count` and `get_supply_limit` check the exact
11-byte key at the decoded offset, including the `SupplyLimit` prefix of
the module name. Both rebuild the key for conditional renewal and probe
again before fetching. Absence returns signed zero (word 11). A fetched
value must have an immediate or boxed i128 tag. The host model supplies
boxed handles; the result relation checks the signed range and uses the
exact immediate encoding for small integers.

For `set_supply_limit`, decoded execution checks the manager role and
authorization before comparing the limit against signed zero. The direct
path compares the signed immediate against word 11. The boxed path assumes
that `obj_cmp` returns a signed result with the correct sign; it never
orders object handles. Negative limits fail with error 390 before any
write. On success the setter stores the amount under `[SupplyLimit, token]`
and emits `supply_limit_set` with the token and a one-field `limit` map.
The proof checks the key and topic bytes and the decoded pair helper.

`preset_supply_count` uses the same authorization and signed guard. It
calls the decoded `is_preset_completed` without entering a new public
scope. A hit renews the completion key before error 395. A miss calls
the private `update` body, which stores the count and emits the
`supply_count_updated` event. Its index, field name, key, and topic are
checked independently of the caller.

`on_created` and `on_destroyed` look up and authorize the controller
in the hook's scope, reject negative amounts, then read the count.
Destruction checks for underflow (392). Creation first computes the
checked difference `i128.max - before`: a negative stored count can
trap here, before the explicit overflow error (391). Only a successful
addition reaches the limit read and comparison (394). Both hooks call
the same decoded private update as the preset operation.

The proofs require in-range values on successful, reached count and
limit reads. They assume faithful host limb projections, construction,
wide addition and subtraction, and signed object comparison. The decoded
helpers widen immediates or sign-extend boxed operands and check both
upper limbs before narrowing. The narrowing trap corresponds to the
source arithmetic failure. Direct signed comparisons and comparisons of
host replies both execute `i64.le_s`; object handles are never ordered
as numbers.

SupplyLimit's `on_transfer` returns unit without host calls. The checked
entry has an empty body. Decoded execution checks both snapshot tags,
the immediate or boxed amount, the transfer-kind vector and the token
address. No snapshot fields or variant payloads are read.

`is_preset_completed` in MaxBalance, InitialLockupPeriod and SupplyLimit
probes `[PresetCompleted, token]` without decoding its value. On a hit,
the decoded code reconstructs the key and renews the entry before returning
the saved presence bit. Both constructions read the checked 15-byte
symbol from memory. The key helper writes outside that literal.
`mark_preset_completed` checks manager authorization, writes the unit
value and emits `preset_completed` with the token and an empty data map.
The decoded caller performs the write and event even on repeat calls.

`set_identity_registry_storage` checks the operator’s manager membership
and authorization before writing the registry address at `[Registry, token]`.
MaxBalance and TimeTransfersLimits write directly. Both country modules
call a private setter, whose decoded body is executed with the forwarded
arguments. The same proof checks the memory-backed key builder in both
forms. The host laws relate the resulting vector and persistent write to
the checked source, including failure of the write.

`set_compliance_address` runs the decoded `get_admin` body without
replacing the setter’s authorization scope. A missing administrator
raises `AdminNotSet` (2001). On a hit, authorization of the returned
administrator must succeed before the persistent write. The third
address is part of the scope, not the principal. The two country
modules call a private setter; the checked function index selects its
actual two-argument body. The other five modules write inline. Both
paths execute the pair helper against the decoded `Compliance` bytes.
The host laws cover the getter, authorization, symbol and vector
creation, and storage write. Scratch memory after the private setter
is unobserved: its caller only drops the result and returns void.

### Allowlist presence and renewal

`allowed` tests the persistent `Allowed` key for the supplied account.
An absent listing returns false without fetching or extending it. On a
hit the private `renew` function rebuilds the pair in scratch memory,
extends the lease (501120 to 518400), then returns true. `is_authorized`
checks both address tags and calls that same public body with the account
alone, retaining the two-argument entry scope. `ListedRead` follows the
decoded local calls and checks the private function index from the typed
program. The host laws relate the memory slice to a vector handle, the
presence result to the storage observation and the extension to the
logical lease operation. Neither caller reads memory after its final call.

`ScopedView` covers `is_user_allowed` in `compliance_transfer_allow`.
Both address tags are checked. The probe and the private renewal each
construct `[AllowedUser, token, user]` using the decoded symbol literal
and three ordered vector pushes. The literal must lie below live key
scratch buffers. The host laws identify each intermediate handle, the
presence observation and the successful branch's lease extension. A miss
returns false without invoking the renewal.

`allow_user` and `disallow_user` check the manager role and authenticate
the operator before running the private membership callback. Each callback
uses the same decoded reader. An existing entry is renewed even when the
requested operation is a no-op or deletes the entry. Only a change emits
an event, after the write or deletion. The second topic identifies the
token and the data map contains the user. The callback returns the token
for every index; the single-user entry supplies index zero.

`batch_allow_users` and `batch_disallow_users` authorize once, including
for an empty vector. `AddressFold` proves the decoded block, loop, address
guard, callback and back edge for lengths below 2³². The packed index
starts at zero and cannot wrap before the exit test. The host laws supply
the packed vector length and the address handle at each input position.
`ScopedBatch` runs the same private callback as the single-user entry,
carrying the token forward. Its induction relates the resulting requests
to the indexed source fold in order, including duplicate users. A later
iteration therefore observes the effects of earlier iterations. The
execution bound counts decoded steps, not Soroban resource charges.

`on_transfer` checks both snapshot tags, the immediate or boxed i128
amount tag, the transfer-kind vector and the token tag. The source amount
must fit i128. The amount and the balances are unused. The vector laws
relate the leading symbol and vector length to the source case. Immediate
symbols compare directly; for boxed symbols the host comparison must
return zero exactly on a match. `Delegated` additionally checks the
address tag of its unused payload. `Forced` and `Recovery` bypass both
account projections. For `Standard` and `Delegated`, the host must supply
the snapshots' address fields. The decoded `permitted` helper calls the
membership reader for the sender and then the recipient before combining
their results, even when the sender qualifies. Two misses raise 388.

### Asset administration calls

The three-address constructor executes the manager initialization loops,
including the private grant, before storing the third argument at `[Sac]`.
The write is reached only after the empty executor loop exits successfully.

`mint`, `clawback` and `set_authorized` in `sac_admin_wrapper` run the
private manager check before reading the instance key `[Sac]`. A missing
role raises 2000. An absent target raises 109. On success, the required
address remains on the operand stack while the method symbol and ordered
argument vector are built. The first two method names are immediate
symbols; `set_authorized` uses a checked 14-byte literal. The decoded
caller checks for a void reply.

`set_admin` instead executes `get_admin`, raises 2001 when there is no
administrator, and requests authorization from the returned address.
The operator stays in the authorization scope but only the new administrator
is passed to the asset contract. The same required target read and void
reply check apply.

The host laws connect the target read, address and amount or boolean
arguments, and the ordinary external dispatch to the source model. The
target is retained through dispatch so that a handle is interpreted in
the invocation that fetched it. External contract behavior is supplied
by the model's call hook. The theorem covers the wrapper's request and
return behavior under that assumption.

### Allowlist policy changes

The `allow` and `disallow` proofs check the private `authorize` body
and its call to the decoded `has_role` export with the `manager` symbol.
Only successfully read ranks must fit `u32`. A missing role raises
`UnauthorizedRole` (2000); operator authorization precedes the presence
test even for a no-op. Only a membership change writes or deletes the
persistent unit value and then emits the corresponding account event
with an empty map. The decoded topic bytes must lie below the pair
helper's scratch region. Host laws relate vector, map and symbol handles
to these values and preserve the order of storage and event effects.

### Empty account hooks

The empty-body proof applies to `on_created` and `on_destroyed` in the
transfer allow-list and time-limit modules, and to `on_destroyed` in both
country modules. The checked projection requires an empty body and fixes
the account snapshot fields and argument types. The decoded entry checks
the map, small or boxed signed amount, and address tags before returning
void without a host request. The logical entry records its argument scope
and validates the signed amount range. The unused record fields and boxed
amount are not unpacked by this WASM body.

### Unsigned wide comparisons

`WideCompare.composed` covers the decoded comparison sequence for two
unsigned 256-bit values. For immediate operands it derives equality and
order from the common tag and payload encoding. If either operand is
boxed, the host must compare the represented values in argument order,
return zero exactly for equality and return a negative signed 64-bit
word exactly for less-than. The proof treats object handles as opaque.
The replay test checks all five comparison sequences in the auditor's
private point validator. These fragments alone establish neither public
key update.

`PointView` checks the private validator called from `register_key` and
`rotate_key`. Both checked projections identify the same function index.
The decoder checks both call sites, the import signatures and all 160
instructions in that body. For a 64-byte input, the proof follows the two
big-endian coordinate reads, short-circuit identity and range checks, and
the equation `y² = x³ − 17` in the BN254 scalar field. Reduction must not
replace the range check. Error 3302 precedes error 3303.

This theorem assumes successful pure host operations for slicing,
conversion, integer construction, comparison and field arithmetic on
the reached operands. It relates their replies to the coordinate values,
the modulus assembled from four limbs and the modular products and
difference. A contract-error request must stop execution. The validator
proof covers the private call only.

`RegisterView` and `RotateView` compose that proof with each public
caller. The checked projections include the private authorization body,
the persistent key, record declarations and error codes. The execution
proof checks the argument tags and point length, calls the decoded
manager guard and nested role reader, and builds the storage key through
the decoded pair helper. Registration probes for presence without decoding
the old value and rejects duplicates with 3300. Rotation requires a value
or fails with 3301. Only a successfully reached rotation read must supply
64 bytes. Its cached value determines the length reply and the old event
field. Both paths validate before writing and publish after writing.

The host laws relate the probe to one logical read, the write to its
storage observation, and the event to the two topics and record. They
assume host maps canonicalize keys: rotation inserts `old_point` before
`new_point`, while the logical event lists `new_point` first. The event
literal must end before both key helpers' scratch areas. The public entry
retains the original argument scope throughout authorization and validation.

### Fixed-length byte reads

The auditor's `get_key` proof uses a mathematical unsigned 32-bit identifier.
It checks the packed argument, executes the pair helper for the persistent
`Key` lookup and checks error 3301 on absence. A successful fetch must pass
the decoded byte-length check before a second pair construction and lifetime
extension. The returned word is the fetched object, not the renewal result.
The host supplies the object length and the vector constructed from the
checked memory slice. Source agreement assumes 64 bytes only for a value
successfully read on this path. The decoded trace also covers the trap
on a wrong length. This getter does not establish either key update.

### Initialization with one manager

`ManagerSeeds` checks the constructor that gives a single account the
`manager` role. It resolves the private initializer and both seed callbacks
by their indices in checked IR. After the existing-administrator check
and write, the account fold runs the role fold. Both step through the
decoded block and loop labels, read item zero, check its tag, execute the
callback, increment the packed index and exit on the next comparison.
The executor vector is empty, so its callback is unreachable.

Some constructors also call a private, zero-argument initializer.
The binder runs before role initialization; the countries initializer
runs afterward. The checked projection includes the extra function's
index and empty body. The decoder checks the call position and executes
the resolved body through its void return before resuming the caller.

The host laws specify lengths and items for just the newly built vectors.
The role callback reads the administrator from storage, including its
missing and malformed paths. Its call target is the private grant body
checked for `grant_role`, not the public authorization wrapper. The proof
uses that body's rank, append, group, event and checked-addition proofs
in the constructor's scope. The representation and range assumptions on
the administrator, rank and group size apply on successful reads along
that path.

### Initialization with empty role lists

Leaderboard V1 supplies three empty vectors to the access-control
initializer. The constructor proof checks its actual private target,
the administrator presence check, the `AdminAlreadySet` error and the
instance write. The two folds execute the decoded block and loop labels.
Given the host's packed-zero length for a fresh empty vector, each
`br_if 1` exits the enclosing block before fetching an element or invoking
a callback. No behavior of the unreachable callbacks is assumed. This
argument does not cover nonempty seed lists.

### Points-only scores

In V1, `LegacyScore` resolves the shared pair helper from the setter
and checks both callers against that index. The setter constructs a
one-field map and performs one persistent write. A missing score causes
the getter to construct a temporary zero record and project `points`
without writing it. A present record must have a valid map representative
and its successfully read points must fit `u32`. The host laws identify
the probe with the logical read, including its failure and attempted
state, and the later fetch and projection with the invocation's map and
packed points. `LegacyReadView.composed` requires the points bound only
after entry and a successful present read.

### Versioned score writes

The three-argument `set_score` proof checks the address and both unsigned
words, the persistent storage declarations, and the two field names and
types. The decoded program writes version 2 before constructing the score.
It inserts `points` before `level`; the host map represents those fields
in canonical key order. `ScoreWrite.Laws` relates the two writes separately
to the model, so a failing second write preserves the attempted first write.
The proof executes the decoded pair helper for each key and checks its
scratch area against the `ScoreVersion` literal. `ScoreView.through` omits
entry initialization for internal calls from a migration.

### Reading and migrating scores

`MigrationView.composed` compares the encoded result and attempted state
of `get_score` with the generated entry. It checks the required score read
before the version read, the absent-version default of 1, and the call to
the private migration body. That body executes the decoded `set_score`
with level zero and constructs the return map again. Missing scores trap.

On a successful version read the value must fit `u32`. For version 1 only
the selected points projection must fit `u32` when it succeeds. A legacy
map need not have a level. For other versions WASM returns the original
map without inspecting its fields. That path requires a canonical current
record with both fields in range; `decode_whole` establishes its logical
decoding. A malformed current map is outside that relation. As elsewhere,
the host laws relate presence and cached fetch to one storage observation,
assume faithful object handles and map projections, and relate storage
failures to the model. The representatives are local to the invocation.

### Manager-authorized upgrades

When the checked public directory also includes `upgrade`, the shared
replay checks the `Bytes32` and operator arguments, the literal `manager`
role, and the actual local call to `has_role`. `ManagerView.nested` executes
that reader without replacing the outer authorization scope. Missing rank
returns `UnauthorizedRole` before authentication. With a rank, the operator
must authenticate before the original hash is passed to `upgradeCode`.
The proof compares attempted state, including renewal on the rank path.

`ManagerView.composed` assumes a valid 32-byte hash, the decoded rank
reader's host laws and a `u32` rank on successful reads. `ManagerUpgrade.Laws`
relates hash length, failure, authorization and upgrade imports to their
logical effects. Installation does not prove properties of the new code.

### Changing a role's administrator

`SetterView.composed` discharges that obligation for `set_role_admin`.
The checked entry includes the authorization prefix, persistent storage
field, read default, write, topics, record fields and constructor arguments.
`SetterView.agrees` checks the remaining statements against the generated
source continuation. `SetterImage` uses the exact continuation decoded by
`AdminImage`, including the private two-word vector helper at both calls.
The helper writes scratch memory below the page limit and above all three
long symbols. Their bytes must survive both calls.

The decoded program reads `[RoleAdmin, role]` once, using the empty symbol
(word 14) on a miss and checking the symbol tag on a hit. It writes the
replacement before emitting `[role_admin_changed, role]` with the previous
and new role in `AdminChange`. The host laws assume a stable typed read,
faithful storage and event effects, and immutable vectors and maps. The map
receives the previous field first; the logical value orders the new field
first. `SetterView.fields` checks that representation. A failed authorization
cannot reach the write; a failed write cannot reach the event.

### Renouncing administration

`RenounceView.composed` joins the authorization frame to the decoded
`renounce_admin` continuation. The checked table fixes both pending-cell
reads, the strict comparison, error, deletion order, topic, principal
and empty map. `RenounceImage` checks the three referenced literals
against the module's data and resolves all imports. The helper and the
continuation have separate termination proofs.

An absent temporary `#PendingAdmin` skips the clock and typed read.
On a hit the program requests the ledger sequence, then reads the record
again. The second read can fail independently: disappearance traps,
and the logical decoder checks both address and deadline. The WASM
instructions check the map tag and the `u32` tag of `live_until_ledger`,
not the address field. Faithful typed storage is an assumption. The
deadline and sequence must fit `u32` when both are reached successfully.
`RenounceView.same` proves that the ABI comparison then agrees with the
source integer comparison, including equality. An active transfer
(sequence at or before the deadline) raises `TransferInProgress` (2009).

On success the contract deletes temporary `#PendingAdmin`, then instance
`#Admin`, then emits `[admin_renounced, old]` with an empty map. The
theorem compares the error or return word and the entire attempted state
before rollback. It assumes faithful ledger, typed map lookup, vector,
symbol, deletion, error and event operations. The cached deadline belongs
to the second read only; the presence probe cannot supply it.

Run `python3 -B -m unittest lean.test_views` to check mutations of source
indices and defaults, absent results, renewal thresholds, inline pushes,
local stores, symbol bytes, the symbol pointer, record arguments, error
codes, authorization imports, call targets and local assignments.

These are **individual export proofs**. The separate interface check covers
linkage and source-derived metadata, but unreached bodies remain opaque to
the proof. The command contributes no whole-contract credit to either
translation baseline.

## Reading the emitted bytes

The expression and host certificates require two checks on the same byte
list. The structured witness must re-encode to the entire file, and the
independent [binary reader](../lean/WasmDecode.lean) must decode the file
to the expected module. The reader follows length prefixes, resolves type
indices, reads imports and exports, and checks the local count, opcodes
and immediate values in every function. It decodes signed constants to
their unsigned bit patterns. It also checks the protocol-30 environment
section and rejects trailing bytes. Contract XDR is compared by exact
re-encoding, not parsed by this reader.

The reader accepts a subset of WASM. It does not validate stack types or
implement instantiation. Both build and independent replay require generic
WASM validation and successful upload in a fresh pinned Soroban host on
ledger 30. This checks linkage even for unused imports. Protocol 28
certificates additionally require an empty import table; the upload check
is not execution on a historical ledger. Standalone Lean does not perform
the host upload. `parseExact` compares both complete metadata sections
starting at the decoded end of the code section, so embedding a valid
suffix in a malformed `contractspecv0` cannot satisfy that check.

## What Lean establishes for expressions

For `u32` expressions, the certificate includes a source table in
declaration order. A call names a function index; it contains no callee
body. The [source evaluator](../lean/CheckedCalls.lean) resolves that
index and evaluates the callee in a fresh argument environment. A missing
entry or exhausted depth bound is distinct from an arithmetic trap and
cannot satisfy the transfer theorem. Induction proves that every bound at
least as large as the expanded expression depth suffices. This depth
measures the source derivation, not Soroban budget.

Lean checks that the expanded witness agrees with the source table at
the entry and every reachable call, including calls in unselected arms.
The Rust projection from typed IR into this table remains trusted. The
table also covers bounded `repeat`: the source entry names its callback
by index, and each iteration evaluates the callback through the table.
The derivation depth bounds each individual callback. A separate induction
on the iteration count handles termination and early traps. Stateful
entries still use a separate semantics.

[WasmExpr.expression](../lean/WasmExpr.lean) proves by structural induction
that evaluating the lowered stack code for **any expression** either pushes
the encoded IR result above an arbitrary initial stack or traps exactly on
IR failure. Both branches and each private call are covered. Division and
remainder trap on zero. Overflow and underflow trap even in nested operands.
For `bit_and`, `bit_or` and `bit_xor`, `bit_pack` proves that operating
on two tagged words gives the bitwise result with the correct tag. AND
and OR preserve it directly; XOR clears it and the emitted OR restores it.
An invalid target stack or unresolved call has a separate outcome.

The [certificate](../lean/ExprCertificate.lean.in) checks two connections:

* `binary` supplies a structured decoding witness. Lean re-encodes it and
  checks equality to every emitted byte, including section lengths, signed
  constants, local declarations, export and function indices, helpers and
  XDR metadata. Each private call carries a finite execution tree; the link
  check matches its callee to the bytes at the actual function index. The
  export rejects malformed argument tags.
* `transfer` also proves that the generated entry has the same success or
  arithmetic failure for every initial state and both inputs. On failure
  `step` rolls back to the initial state. On success only the call frame
  changes. Since these modules have no host imports there are no ledger
  effects. `guard_execution` proves the `u32` argument guards, and
  `arithmetic_execution` proves the decoded instruction sequence for each
  operation, including its scratch local, overflow branch and result tag.
  `invoke_eq` connects this instruction execution to the induction proof.
  [WasmControl.simulate](../lean/WasmControl.lean) lifts the structured
  calculation to a finite execution derivation over decoded instructions.
  It threads locals and the operand stack through sequences, compares
  operands by opcode and executes the selected branch. Calls look up the
  decoded body at the instruction's index, run it with fresh locals and
  restore the caller's locals. `transfer` requires such a derivation from
  the actual export for both valid arguments and malformed tags.
* [WasmExecute.verify](../lean/WasmExecute.lean) proves the result is
  unique and agrees with a deterministic interpreter for every sufficiently
  large evaluation depth. The interpreter reads the decoded table and
  finds branch boundaries by counting nested blocks. It takes no source
  tree or branch witness. A prefix lemma handles arbitrary remaining
  instructions, including calls that trap. Exhaustion is distinct from
  a trap and cannot satisfy the convergence claim. This bound is not a
  Soroban budget. Correspondence to the production VM is still assumed.

### Reading the evidence

1. **Artifact identity** compares the ordinary and proof-producing builds
   byte for byte. `verify` reports supplied file identity under `artifact`.
2. **Structural replay** checks the certificate for those bytes. The corpus
   gate runs a separate `check-translation`; `verify` checks its generated
   file only. Neither result implies an execution theorem.
3. **Logical model agreement** refers to the particular fragment theorem
   in that file. For example, interpreting a recovered `Flow` in `SoroM`
   can give the same result and observations as a generated entry without
   proving that the decoded stack machine implements that flow.
4. **Decoded execution preservation** requires a link from the parsed
   export through instruction and host transitions to termination,
   return or failure, attempted observations and committed state. An
   independent **checked IR correspondence** theorem must also connect
   the source evaluator to the entry. `not assessed` gives no credit
    for either link; it does not discount existing fragment proofs.
5. **Composition** requires a theorem joining both links on the supplied
   bytes for every export. The report lists `composed_theorem` per replay and
   `original.composed` for the pinned corpus. `remaining_composition`
   includes structurally replayed examples that lack this theorem. The
   gate requires the exact paths in
   [`lean/composed-examples.txt`](../lean/composed-examples.txt), independently
   of the larger structural replay baseline. The
   [evidence registry](../lean/evidence.py) supplies the exact declaration
   names to both Lean and the report. Replay rejects a missing theorem,
   a definition in place of a theorem, or a dependency on an axiom other
   than `propext`, `Quot.sound` or `Classical.choice`. Reviewing the
   theorem statements and their platform assumptions remains necessary.

The first execution gate is Counter, including overflow, write failure,
TTL failure and rollback. A second gate checks the source link for Counter
and a multi-export contract, including witness mutations. Before expanding the
corpus, compose storage with repeat, repeat with another arithmetic export,
and calls in a real account without contract-specific interpreters.

### Counter: from decoded instructions to the generated entry

```sh
target/debug/soro build examples/counter/counter.soro --prove-translation --out target/counter.wasm
target/debug/soro check-translation examples/counter/counter.soro --artifact target/counter.wasm
python3 lean/execution.py target/counter.wasm --out target/counter.execution.lean
lean -DwarningAsError=true target/counter.execution.lean
```

Run both checks. The first authenticates the certificate, including ABI
metadata and host upload. The second reads the supplied bytes and the
fresh shared entry model. It checks a stronger statement about execution
without running the WASM backend. The corpus gate requires both for Counter.

`WasmExecution.execute` selects the decoded export, initializes locals,
steps the operand stack and branches, and resolves calls by import index.
Each host request carries its ordered arguments and a continuation for
the returned word. `WasmStorage.instructions` proves the resulting tree by
executing instruction sequences. `WasmStorage.preservation` rules out invalid
execution and fuel exhaustion for every reply, and relates the tree to
a checked update for any implementation of the stated storage operations.
`CounterExecution.transfer` compares the entire pre-rollback outcome to
`entry_increment`, including the attempted trace. It compares the packed
success value and poststate and restores the input state on failure.

Successful reads must produce a `u32` or absence. A presence check and
immediately following fetch observe one stable logical read. The host
maps canonical short keys to locations, interprets tagged arguments,
and stops on a failed request. The reachable `unreachable` instruction
for a well-typed read denotes arithmetic overflow. `failure_paths`
also allows a host to fail the write or renewal independently; it proves
rollback and retains the trace at that point. This is conditional failure
reasoning, not a claim that archival can occur between a successful read
and write in the shared model. Host operations must terminate; resources,
production VM correspondence and the checked-IR source link are separate
obligations. This result does not extend to other `Flow` certificates.

### Independent source evaluation

The same execution command also checks `Counter` and the constructor
and getter of `examples/deployer/contract.soro`. Inspect the data with
`target/debug/soro emit-lean examples/counter/counter.soro --checked-ir`.
The Rust projection walks typed expressions, statements, storage and
export signatures without consulting the WASM or the Lean entry emitter.
It rejects unsupported nodes. Lean compares the resulting program with
the complete reviewed tables in `SourceAgreement.lean` before applying
the correspondence theorems. `CheckedSource.invoke` uses its own local
environment, storage lookup, expression evaluator and statement order.
It shares the logical host operations with the entry model.

`Artifact.composed` joins the source and execution results for Counter:
the entire uncommitted result and state of the decoded invocation equal
those of the independently evaluated program with an encoded return.
Changing the proposed
increment, constructor write or getter fallback without changing the
reviewed table fails the kernel check. This argument begins at the
reified checked program: faithful extraction from the in-memory Rust IR,
parsing and type checking are not proved by Lean. A standalone certificate
must be compared with the fresh projection and original WASM.

### Deployer child: both exports

```sh
target/debug/soro build examples/deployer/contract.soro --prove-translation --out target/child.wasm
target/debug/soro check-translation examples/deployer/contract.soro --artifact target/child.wasm
python3 lean/execution.py --child target/child.wasm --out target/child.execution.lean
lean -DwarningAsError=true target/child.execution.lean
```

`ChildArtifact.composed` checks the projected table and full metadata,
then joins the constructor and getter to `CheckedSource.invoke`. The
constructor accepts a tagged `u32` and returns the unit word after a
successful write. The getter traps when storage is absent. The proof
compares uncommitted results and states, including attempted observations.
It assumes a stable logical read yielding absence or a valid `u32`, the
same transaction boundary and platform assumptions as Counter. The
`WasmAccess` lemmas handle an arbitrary short key on the shared machine.

### Arithmetic: joining the existing instruction proof

For `examples/cross_contract/contract_a.soro`, the corpus runner extends
the freshly replayed expression certificate with `ArithmeticAgreement.lean.in`.
It checks the complete projected table, including argument order, and
proves that its evaluated action equals the generated entry. The composed
theorem uses `WasmExecute.Verified` for the same bytes: the decoded run
converges to a unique result, either a tagged sum or a trap on overflow.
The source has no attempted observations and rolls back on overflow.

### Two-field records

`python3 lean/execution.py --pair FILE.wasm` checks `custom_types`.
`CheckedPair` evaluates named two-`u32` records, field selection, default
reads, writes, checked addition and local calls to zero-argument getters.
`get_state` returns the stored record or constructs a map with both fields
zero. `increment` calls this getter in a fresh local frame without changing
the invocation scope. The decoded instructions project `count`, add the
argument, and store the sum in `count` and the argument in `last_incr`.
Overflow traps before map construction for the write. The frame bounds
are 17 for the getter and 43 for the increment, with arbitrary extra fuel.

`PairAgreement.Laws` assumes that a presence check followed by a fetch
represents one stable, typed read of the instance cell. Present records
must be maps with the two declared `u32` fields. Map construction and
lookup must implement the indicated field operations on abstract handles.
The write must match the logical storage transition, including failure.
On these well-typed inputs the only reachable instruction trap is
arithmetic overflow. The request trees terminate even for arbitrary host
replies; termination of the host operations themselves remains assumed.

### Big-endian byte arithmetic

`python3 lean/execution.py --byte-sum FILE.wasm` checks `eth_abi/eth_abi`.
`CheckedByteExpr` evaluates named bindings, length checks, slices, big-endian
conversions, wrapping addition and concatenation independently of the
decoded request machine. For inputs with a `u32` length, `exec` traps above
128 bytes and raises `Decode` below 96. Otherwise it preserves the first
32 bytes and appends the big-endian sum of the next two words modulo
2²⁵⁶. Bytes past offset 96 do not contribute to the result.

`ByteSumAgreement.Laws` relates abstract handles to byte strings and
unsigned 256-bit words. It assumes correct lengths, in-bounds slices,
conversions, concatenation, construction from four maximum limbs, checked
subtraction, and the platform encodings for one and void. The addition
import must return void on overflow and the exact non-void sum otherwise.
Lean checks that the decoded overflow branch computes
`y - (MAX - x) - 1`, that each subtraction is in range, and that both
branches implement the source modulus. The trap and error imports must
produce the corresponding logical failures. Termination of the request
tree is proved separately for arbitrary replies; actual host termination
and sufficient resources remain platform assumptions.

### Nested numeric branches

`python3 lean/execution.py --parity FILE.wasm` checks `alloc/alloc`.
The numeric evaluator supports subtraction, division by a positive `u32`
literal and equality branches that evaluate only the selected arm. For
every `u32` input and frame budget of at least 67, the decoded machine
returns the packed result or traps on multiplication overflow. The proof
follows both calls to the shared multiplication helper on nonzero inputs.
It shows that subtraction is reached only for a positive even input and
that a failed computation leaves the original state intact. Neither outcome
attempts a host effect. This import-free module requires no child or
storage laws beyond the general VM and input assumptions.

### Guarded increments

`python3 lean/execution.py --guarded FILE.wasm` checks both exports of
`increment_with_pause`. `CheckedGuard` combines the address evaluator,
an ordered list of boolean child calls and the numeric statement evaluator.
The decoded execution proof follows the required `PAUSE` read, calls
`paused` with an empty argument vector and checks the boolean result.
A true response requests contract error 1. Only a false response reaches
Counter's read, checked increment, write and lifetime extension.

The per-import laws require related address handles, stable typed reads,
successful empty-vector creation and a logical child hook matching the
ordinary call, including failures. The contract-error import must abort;
writes and lifetime extensions must match the logical host. No particular
implementation of the child is assumed. `playTracked` labels an unreachable
trap using the host request history: a missing guard is a logical trap,
while overflow after a typed count read is an arithmetic failure. WASM
itself does not distinguish those labels. `constant_trap` proves that
using a fixed label recovers the ordinary request interpreter.

### Address-indexed counters

`python3 lean/execution.py --indexed FILE.wasm` checks both exports of
`tallies/tallies`. `CheckedIndexed` resolves address-indexed cells and
local calls by name. The local call to `total` runs with a fresh local
environment and preserves the `increment` invocation scope. The decoded
frame machine executes the call and resumes the caller only on success.
The proofs cover all execution budgets of at least 26 steps for `total`
and 43 for `increment`, and every `u32` increment. They check the zero
default and distinguish arithmetic overflow before a write from a host
failure during a write.

The platform must represent the supplied address and construct the
ordered vector key from the `Counter` symbol and that address. A stable,
typed persistent lookup represents the logical read: presence records
the read and the fetch consumes the cached word. Authorization and writes
must match the logical host, including failures. Under these assumptions
the composed statements compare the stateful computations, including
attempted effects, before rollback. Termination of the decoded request
tree is separate from termination of host operations.

### Scoped authorization

`python3 lean/execution.py --scoped FILE.wasm` checks `deep_contract_auth/a`.
`CheckedInvocation` evaluates bindings, symbols, vectors, records sorted by
field name, grants and two-address calls. `ScopeSource.agrees` relates the
reviewed table to `entry_call_b`. The decoded execution constructs a single
grant for C's `authorized_fn_c` with the current address and no descendants.
Only after that grant succeeds does A call B's `authorized_fn_b` with the
current address and C. The receipt must be unit.

`ScopeAgreement.Laws` assumes canonical logical handles, pure map and vector
operations, symbol reads from the initialized memory, and the correct current
address. The grant and call imports must implement `authorizeCalls` and the
logical B dispatch, including failure and attempted effects. This assumes
the external route; the separate proofs of B and C do not verify routing.
`ScopeArtifact.composed` equates computations before rollback. Termination
of the decoded request tree holds for arbitrary replies; host termination
and sufficient resources are separate assumptions.

### Owner-authorized deployment

`python3 lean/execution.py --deploy FILE.wasm` checks the constructor
and `deploy` in `deployer/deployer`. The address evaluator resolves the
hash, salt and constructor arguments by name and distinguishes address,
word and unit returns. The decoded machine checks both byte lengths
and the vector tag. It reads the owner under the direct `admin` symbol,
traps if absent, requests authorization and then obtains the current
contract address. The creation request uses that address, the code hash,
the salt and the argument vector in that order. An authorization failure
prevents the creation request.

`DeployAgreement.Laws` relates address, byte and vector handles to logical
values. It requires a stable typed owner read, matching storage writes and
authorization, and correct size and current-address imports. The creation
law applies at the actual self address in the post-authorization state.
The platform must implement the logical deployment hook, including failure,
constructor effects and the returned address. The default hook uses
`Network.deploy`; correspondence of the deployed code and constructor
route to that model is a platform assumption. `DeployArtifact.deployment`
compares the stateful computations for two 32-byte inputs and any argument
vector. `DeployArtifact.terminates` covers arbitrary request replies,
including malformed results, independently of host termination.

### Swap: signed amounts and ordered token calls

`python3 lean/execution.py --swap FILE.wasm` checks `swap/swap` against
the supplied bytes. `CheckedSettlement` evaluates named arguments, minimum
checks, scoped authorization, private calls, current-address expressions
and checked subtraction. `SwapArtifact.composed` joins the reviewed table
and the exact decoded module, including the three private WASM functions.

The entry checks B's offer first (`TooLittleB`, 1), then A's (`TooLittleA`,
2). It authorizes each seller with that seller's token order, offer and
minimum. Each settlement deposits the offer, pays the buyer and refunds
the difference to the seller. The proof compares the stateful computations
before rollback: a failure stops the remaining calls while retaining the
attempted observations. It does not require positive amounts or distinct
addresses. Whether a token accepts a particular transfer is a host result.

`SettlementFrames` executes the local calls with the shared WASM stack
machine. The request tree terminates for correctly tagged inputs and
arbitrary host replies with 227 units of interpreter fuel. `SignedLimbs`
proves signed immediate ordering and retagging, and that testing both high
limbs against the sign extension of the retained half accepts exactly the
differences in the `i128` range. The overflow trap maps to an arithmetic
failure after the deposit and payment and before the refund.

`SettlementArithmetic.Laws` assumes faithful numeric encodings, object
comparison, limb extraction and assembly, and signed `i256` subtraction.
`SwapAgreement.Laws` assumes logical object handles, pure vector operations,
current-address lookup, and scoped authorization, contract errors and
unit-returning token calls matching the corresponding host operations.
The transfer hook determines child effects and failures. Properties of the
token contracts themselves require separate interface guarantees.

### Modular account registration and two-pass delegation

`python3 lean/execution.py --delegates FILE.wasm` checks both exports of
`modular_account`. `CheckedAddressFold` resolves named address vectors,
unit accumulators, callbacks and errors in the projected checked IR. The
second fold can use the `verified` binding only after the first succeeds.
`DelegateArtifact` checks the reviewed table and decodes the exact module
and metadata. The execution proof uses `WasmExecution.frames` for all
three private callbacks and for the transition between the two loops.

* `__constructor` stores unit at each persistent `['Signer', address]`
  key in input order, including duplicates.
* `__check_auth` fetches the delegated signers. An empty list raises
  `InsufficientDelegates` (2). The first pass checks membership and raises
  `UnknownDelegate` (1) on a miss. Only after every check succeeds does
  the second pass request delegation in the original order.

`AddressFrames.walk` tracks the packed cursor, unit accumulator and live
vector across local calls. For `n < 2^32` addresses, `23*n + 29` units of
interpreter fuel suffice for registration and `46*n + 62` for authentication.
These bounds assume the host returns the designated vector and its true
length. `DelegateAgreement.count_ok` proves that substituting the known
length for repeated count requests preserves the stateful computation.

`DelegateAgreement.Laws` assumes typed object handles, pure vector operations,
stable indexed reads, and storage, rejection and delegation imports matching
their logical operations. Authentication requires a 32-byte payload and
unit signature. Its theorem compares the result and full state before
rollback, including attempted effects on failure. The host supplies the
signer list and enforces delegation policy.

### One-of-N signer registration and authentication

`python3 lean/execution.py --signers FILE.wasm` checks both exports of
`multisig_1_of_n_account`. `CheckedMembership` resolves the constructor's
callback, write index, membership index and three verification arguments
from the typed projection. `SignerArtifact` binds these results to the
decoded imports, exports, bodies, memory segment and exact metadata.

* The constructor writes unit to the instance key `['Signer', key]` for
  every 32-byte key in order. An empty vector performs no writes. Repeated
  keys cause repeated writes. `WasmVectorFold.walk` follows the packed
  index through the callback and back to the loop header without wrapping.
  With the actual count `n < 2^32`, `22*n + 25` interpreter steps suffice.
* `__check_auth` reads `public_key` using the ten bytes at memory offset
  zero. An absent key raises `UnknownSigner` (1) before signature extraction.
  For a member, it reads `signature` and asks the Ed25519 host to verify
  the same public key, the supplied payload and the signature, in that order.
  The decoded request tree terminates with 52 steps for arbitrary replies.

The correspondence assumes typed handles, accurate vector lengths and
reads, and pure vector construction, symbol creation and record access.
Keys and payloads have 32 bytes and signatures have 64. `SignerAgreement.Laws`
relates each storage, error and verification import to its logical operation.
Equality before rollback includes attempted writes and verification failures;
the cryptographic implementation and resource sufficiency remain assumptions.

### Ed25519 verification and bounded key conversion

`python3 lean/execution.py --key-fold FILE.wasm` checks all three exports of
`openzeppelin/multisig_smart_account/ed25519_verifier`. `CheckedByteFold`
uses the byte evaluator for the verification request and the conversion
expression. It resolves the fold callback and local converter by name.
`KeyArtifact` checks the projected program and the complete decoded module,
including the private callback.

* `verify` passes the 32-byte public key, payload and 64-byte signature to
  the host in that order. Only a successful verification returns true.
  A failure preserves the logical error and attempted observations.
* `canonicalize_key` checks the width and returns the original byte handle.
* `batch_canonicalize_key` starts with an empty vector. Each iteration reads
  the next key, checks its width, calls the private callback and enters the
  local converter, which checks the width again. The result contains the
  same bytes in input order, including duplicates.

`WasmVectorFold.loop_run` proves the loop invariant on the decoded block,
loop and local-call frames. For `n < 2^32` keys, the tagged cursor reaches
the bound without wrapping. Given the correct count reply, `22*n + 23`
units of interpreter fuel suffice, including for an empty vector. This
is a proof bound, not a Soroban resource estimate.

`KeyAgreement.Laws` assumes correctly tagged logical handles, accurate
byte and vector lengths, stable zero-based reads, and pure vector creation
and append with sufficient resources. Batch correspondence requires each
key to be 32 bytes. The crypto import must implement the logical Ed25519
hook, including failure. The proof does not verify the cryptographic
implementation.

### Indexed records with enum fields

`python3 lean/execution.py --records FILE.wasm` checks `records/records`
for all `u32` IDs and amounts. `CheckedIndexedRecord` evaluates each index
expression separately, including the index for the TTL extension and the
second event topic. It resolves named fields and evaluates only the selected
enum branch. The three `RecordsArtifact` theorems link this evaluation to
the instructions decoded from the supplied module.

* `save` rejects zero with `Empty` (2). Otherwise it writes an `Open` entry
  to temporary storage, renews the same key with threshold 50 and target
  100, then emits the amount with topics `['entry', id]`.
* `amount` reports `Missing` (1) for an absent key. It checks the status
  vector length, returns the stored amount for `Open`, and returns zero for
  `Closed`. The execution proof covers immediate and object symbol comparisons.
* `remove` deletes the temporary entry at the supplied ID.

`RecordsAgreement.Laws` assumes a stable typed read across presence and
fetch, a `u32` amount, a well-formed two-case status, and logical handles
for vectors, maps and symbols. Object comparison must report equality
exactly for matching tags. Storage, renewal, event and error imports must
implement the corresponding logical operations. Equality before rollback
preserves attempted effects and short-circuiting, including failure after
the write. Malformed stored rows are outside the correspondence claim.
The decoded request trees terminate for arbitrary replies on typed inputs.

### Forwarded upgrades and migration

`python3 lean/execution.py --upgrader FILE.wasm` checks all three exports
of `openzeppelin/upgradeable/upgrader`. The constructor stores the owner.
Both other exports read the instance key `['Owner']`, report `OwnerNotSet`
(2100) if absent, authorize the stored address and call the target's
`upgrade` with the 32-byte hash followed by the operator. Only
`upgrade_and_migrate` then calls `migrate` on the same target with the
supplied argument vector. The checked evaluator binds the dynamic result
and checks it against unit. The decoded proof covers both immediate
equality and the object-comparison import, and traps on a non-unit result.

`UpgraderAgreement.Laws` assumes stable typed storage, correct address
and vector handles, byte lengths, vector construction, error reporting,
authorization and the two external dispatches. A successful typed upgrade
must return unit. For dynamic results, the immediate encoding must identify
unit exactly, and the host comparison for object words must return zero
exactly for unit. The proof assumes that the external routes implement
the logical hooks; it does not establish the target's migration behavior.
Equality of the stateful computations includes attempted effects before a
failure, including a successful upgrade followed by a failed migration.
The same rollback rule applies to both computations. Termination of each
decoded request tree is checked independently of the host laws.

### Owner-authorized upgrades

`python3 lean/execution.py --owner FILE.wasm` checks all three exports of
`upgrade/old_contract`. `CheckedAddress` resolves named address cells and
local bindings, executes effects in order and returns a word or unit.
The checked table fixes the instance key, the version constant and the
authorization before the upgrade request. The decoded execution proof
checks these on the same module, including the hash length check, the
missing-owner trap and the address tag check. Termination covers every
reply to each request. Composition assumes a 32-byte hash.

The host laws assume related address and byte handles, successful vector
construction and a stable typed read across presence and fetch. The
presence operation performs the logical read; the fetch returns its
cached address. Writes, authorization in the current scope and code
replacement must have the effects and failures of their logical host
operations. The proof covers the request to install the hash, not the
behavior of the subsequently installed program.

`--migration` checks all five exports of `upgrade/new_contract`. The
constructor writes both owner cells. `handle_upgrade` requires the old
owner and authorizes it before reading the successor. It writes back
the existing successor if present, or the old owner otherwise. `upgrade`
uses the successor. `WasmAddressRead.lookup_run` keeps the pending write
destination on the operand stack across the conditional read. The two
contracts share the same per-cell host laws and read theorem. The proof
does not assume that the two addresses are equal or that the constructor
ran before migration.

### Calls returning a word

`python3 lean/execution.py --word-dispatch FILE.wasm` checks
`cross_contract/contract_b`. `CheckedDispatch` resolves named arguments in
the checked entry and calls the logical interface in source order.
The shared WASM machine checks the address and numeric tags, constructs
the argument vector, calls the short symbol `add`, then checks the
returned word. The execution theorem covers arbitrary replies, including
a trap for a bad result tag. The composition equates the entire host
computation with the source computation followed by ABI encoding.

This assumes an address handle representing the logical destination,
successful vector allocation and appends, and an ordinary call with
the same effects and failures as the typed logical hook. Successful
hook results must be in the `u32` range. The callee is not assumed to
perform addition. Even if it does, swapping the operands changes the
observed request and fails the checked table and module comparisons.

### Address authorization

`python3 lean/execution.py --auth FILE.wasm --out auth.lean` checks
`deep_contract_auth/c`. The shared object tag check precedes the
authorization request. The proof assumes that the address handle
represents the input and that the host import authorizes it against
the current invocation scope, including the logical failure behavior.
The independent table fixes the address parameter and the unscoped
authorization statement. This proof concerns the receiving contract;
it does not establish the parent contracts' authorization trees.

`--dispatch` checks `deep_contract_auth/b`. The memory reader binds
the initial data segment, exported memory, function signature, imports
and metadata to the same bytes as the instruction proof. `WasmDispatch`
derives the authorization request, symbol read from memory, argument
vector construction, child invocation and unit receipt check in order.
The host laws relate address and object handles to their logical values,
require successful symbol and vector creation, and map the call to the
logical child hook, including rejection. The statement compares the
complete computations, including the attempted host call. It does not
require that the deployed child actually implement any particular code.

### Boolean storage

`python3 lean/execution.py --pause FILE.wasm --out pause.lean` checks
both exports of Pause. `CheckedSource.Flags` distinguishes interfaces
with boolean cells, arguments and results from numeric interfaces.
The scalar evaluator represents false and true as zero and one.
`WasmFlags` proves the getter and setter on the shared decoded machine.
The storage adapter assumes a stable typed read between the presence
check and fetch. Missing values select the declared default. The proofs
compare the complete logical computations for both boolean inputs.

### Local arithmetic calls

`python3 lean/execution.py --math FILE.wasm --out math.lean` checks the
private `double` function and the public `sum` export together. The
source evaluator looks up a unary helper in a separate table, evaluates
its argument in the caller and binds the parameter in a fresh environment.
It accepts single-expression helpers and bounds call depth by the number
of helpers. The reviewed table fixes the complete acyclic call graph.

`WasmScale.execution` uses the same local call frames as the effectful
repeat proof. It preserves the first operand across the call, propagates
multiplication overflow before the addition, and handles overflow of the
addition separately. `ScaleArtifact.composed` relates the decoded result
to the checked source computation for every pair of typed inputs and
every execution budget of at least 32 steps per path. It checks the
successful frame, rollback on either trap, and absence of observations.

### Event counter

`python3 lean/execution.py --events FILE.wasm --out events.lean` checks the
event counter after artifact replay. `WasmIncrement` derives a storage
read with a zero default and checked increment before an arbitrary
continuation. `WasmEventRequests` uses that continuation to prove that
the write precedes construction of the ordered topic vector and the
event request. Overflow terminates before the write. The source table
records the checked IR's symbol topics and data expression; the exact
metadata check also covers the event declaration and documentation.

The theorem assumes that reads are stable and typed, vector construction
succeeds, and writes and event requests implement the logical operations.
Intermediate vector handles are abstract. The result compares the
uncommitted state and trace, including any attempted writes on failure,
under the same rollback convention as Counter.

The `--errors` option checks the limited counter. Here the increment
leaves its tagged result on the stack for comparison with the limit.
`WasmLimit` proves that a sum above five requests a contract error before
any write. The host law maps this request to `LimitReached` (code 1).
Arithmetic overflow traps earlier. The projected table records the
comparison operands and resolved error code; the metadata check also
binds that code to its exported name.

### Storage sequences and lifetimes

`python3 lean/execution.py --ttl FILE.wasm --out ttl.lean` checks all four
exports of `examples/ttl/ttl.soro`. `WasmBatch.sequence` proves execution
for lists of writes and lifetime extensions by induction. The proof covers
the vector keys, argument order, discarded host results and final unit
word. Its host laws apply only to the requests in the selected method.
They assume successful vector construction and the logical storage and
renewal operations, including their failure behavior.

The independent source table records signed storage types, literals,
durabilities and both lifetime arguments. `LifetimeArtifact.transfer`
compares the resulting computations before rollback. In particular, a
failed write stops the sequence before any later write. The proof uses
the shared transaction convention and assumes adequate resources.

### Composing a write, a loop and local calls

Run `python3 lean/composition.py` after building `soro`. This is also
required by the corpus gate. The separate `effectful_repeat.soro` fixture
is outside the 125 examples. It has two public exports. One folds over
indices with a private callback that writes the current accumulator
before adding the index. Both the callback and the arithmetic export
call the same checked addition helper.

`WasmFrames` extends the stack transitions with zero-arity block and
loop labels, branches and direct calls. The continuation of a suspended
host request retains the caller. `EffectfulRepeat` proves the resulting
trace for every pair of valid input words by induction on the remaining
iterations. It establishes a sufficient execution depth, not a fee or
budget bound. `RepeatAgreement` uses the same storage handler as Counter
and proves equality to the generated actions, including failure after a
write. This fixture demonstrates execution composition; it does not add
an independently evaluated source table.

### Checking whole examples

With Lean 4.36 on PATH, run `cargo build --locked` and then
`python3 lean/translation.py`. The CI proof job runs this check for
protocol 30. Each non-test example must build normally. A certified
build must produce the same bytes and pass `check-translation`. Only
an explicit coverage rejection with no output files counts as unsupported.

The report at `target/verification/translation.json` lists the result
for each source. CI compares paths, not just counts, against
[`lean/replayed-examples.txt`](../lean/replayed-examples.txt).
Review additions and update the list when extending coverage. A new
success cannot hide a regression in another example. This check
measures artifact replay separately from execution and source correspondence.

The `original` field tracks the fixed goal of 125 complete contracts at
`6a7b493d339eecfe3052cc53889d64b0841b201d`. The
[SHA-256 manifest](../lean/example-corpus.sha256) binds each original
non-test source path and contents. A missing or modified source fails
the run even when it has never certified. New examples enter the overall
regression check but cannot replace an original. To verify the snapshot
from a checkout of that commit, run `sha256sum -c` with the absolute
path to the manifest from the proof branch. This pins the example
sources, not the compiler, imported libraries or platform assumptions.

### Bounded iteration

An entry `sum(n: u32, x: u32) -> u32` can return `repeat(n, x, step)`
with a private two-argument `u32` expression as its callback. The
[loop proof](../lean/WasmLoop.lean) checks the decoded loop template and
derives a finite execution by induction on the remaining count. The
tagged index increases without wrapping, even at the maximum count.
Each iteration requires a decoded call derivation at the actual callback
index. A trap stops the loop, and a count of zero returns the initial
accumulator. The [loop interpreter](../lean/WasmRepeatExecute.lean)
executes the decoded block, loop, conditional exit and back-edge. It
retains the loop continuation and dispatches calls through the decoded
function table. `verify` proves convergence and uniqueness, including
malformed tags. This interpreter handles one block around a single loop,
not arbitrary nested labels. Execution assumes sufficient budget for all
iterations; the theorem does not say that the network affords that budget.

### Signed expressions

For a single export with two `i32` parameters and an `i32` result, the
[signed certificate](../lean/SignedCertificate.lean.in) covers trees of
constants, parameters and checked `+`, `-`, `*`, `/` and `%`. Its target
[interpreter](../lean/WasmSigned.lean) runs the body read from the byte
list. `run_emit` proves execution with arbitrary stack and continuation;
`run_body` includes both argument guards. The proof bounds intermediate
values in signed 64 bits, checks the wrap/sign-extension test against the
signed 32-bit range, and uses truncating division and remainder. Dividing
the minimum `i32` by `-1` fails the range check. Remainder in that case
returns zero.

This interpreter treats the guard and scratch-local sequences as blocks
and represents a shift and tag insertion by their arithmetic meaning.
The interpretation of those blocks still needs refinement to the VM.

### Wide integer expressions

For two parameters and a result of the same type (`u64`, `i64`, `u128`,
`i128`, `u256` or `i256`), the [wide checker](../lean/WasmWide.lean)
recovers an arithmetic tree from the decoded operand stack. It supports
the five checked operators and immediate literals in a single exported
expression. It excludes object literals and the optimized `i128` helpers
for eight or more uses of an operator.

The checker follows actual helper indices and import names. It checks
the tag guards, conversion bodies and arithmetic helper templates.
For 64-bit addition and subtraction it proves the overflow test on
unsigned words or sign bits. For multiplication it proves the division
check on the wrapped result, including the signed division trap. For
128-bit narrowing it proves that the high half must equal zero or the
sign extension of the retained half.

The [transfer theorem](../lean/WideCertificate.lean.in) uses logical
integers for related immediate and object representations. It assumes
correct host conversion, 256-bit arithmetic, and sufficient allocation
budget. The proof shows that the only signed division overflow is the
minimum value divided by `-1`. For signed remainder it checks the
widened 128-bit path and the 256-bit `-1` shortcut. It proves the
intermediate product and the remainder both lie between the dividend
and zero. Dividing by zero traps. The mapping from helper instruction
blocks to these logical operations remains trusted, as does the object
representation. The proof does not cover forged handles.

### Fixed-width key batches

For the OpenZeppelin Ed25519 verifier, `WasmKeyFold.read` checks the
imports, all four bodies (including the private callback), three export
indices and ABI metadata. It recovers the verification operands and key
width. The verifier compares the request, including argument order and
host failure, assuming the host implements Ed25519 verification.

The batch proof applies to ABI-valid vectors of fewer than 2³² keys,
each exactly 32 bytes. `loop_correct` proves that the tagged cursor
advances without wrapping, stops at the vector bound, and appends keys
in order. The decoded loop is interpreted as a block over the unread
suffix, assuming faithful vector length, lookup and push. `fold_eq`
proves the corresponding result for the checked model's indexed fold.
Malformed vector elements are outside the typed entry theorem.

### Scoped token settlement

`WasmSettlement` checks the `swap` module, including both scoped
authorizations, the local settlement function, signed widening and
narrowing helpers, and the three transfer calls in each leg. It reads
the two rejection codes and both sets of five settlement arguments.
The immediate signed comparison preserves order because both payloads
carry the same tag. The difference of two `i128` values fits in `i256`;
the high-limb test implements the `i128` range check before refunding.

The object branch assumes signed numeric comparison and faithful limb
conversion and subtraction by the host. Child transfers use the modeled
token replies, including rejection and rollback. The host regression
checks that failure of the second leg restores the first asset's balances.

### Forwarded upgrades

For the OpenZeppelin upgrader, the host checker binds the owner read
and authorization, destination, hash and operator, then checks the
optional dynamic invocation on that same destination. The migration
arguments come from the fourth parameter. A non-void migration result
traps and rolls back the preceding upgrade in the modeled world.
`void_agreement` checks both comparison tails assuming immediate void
is represented by 2 and host object comparison with void returns zero
exactly for an equal value. The transfer uses the modeled child replies;
it does not prove the behavior of arbitrary upgraded contracts.

### Delegated signers

For `modular_account`, `WasmDelegates.read` checks constructor registration,
the delegated-signer lookup, the nonempty check and two consecutive loops.
It checks the vector key construction and recovers the storage class and
both rejection codes. The first loop must finish checking every signer
before the second loop can delegate. `walk_eq` establishes the ordered
effectful fold for any callback, including failure partway through.
The transfer compares attempted observations as well as committed state.

The loop model consumes one typed address per iteration. The tagged
counter lemma assumes the ABI vector length fits in `u32`. The host is
responsible for providing the delegated-signer list and enforcing the
authorization rules modeled by `delegatedSigners` and `delegateAuth`.

### One-of-N signature accounts

`WasmSigners.read` uses a multi-function memory reader to bind the
constructor, private registration callback and `__check_auth` to the
module. The public key field name comes from the active data segment.
The key used for membership must also be the key passed to Ed25519.
The signature field is read only after the membership check succeeds.
The theorem assumes an ABI-valid vector of 32-byte keys with a `u32`
length and a canonical signature record with 32- and 64-byte fields.
The proof discharges the corresponding per-element and field guards.
It compares host requests, assuming the modeled Ed25519 result.

### Two-field record storage

The indexed variant in `WasmEnumRecord` checks the `records` example.
It recovers the numeric guard, both rejection codes, storage class,
TTL threshold and renewal target, and the inactive case result. It
checks that the same indexed key is used for the write, extension, read
and deletion. The event topics and datum are checked after renewal.
The status match requires a one-element vector and checks both immediate
and object symbol comparisons. The host relation assumes canonical
records, valid enum vectors and symbol equality consistent with the
host's object comparison. The transfer covers all three exports.

The [record reader](../lean/WasmRecord.lean) handles a getter with a
literal default and an update through a local call, as in `custom_types`.
Both fields are `u32` with short symbol names. It checks the getter index,
map construction, field lookup, checked addition, write operands and
return local. The binary equality includes the record declaration, field
order and public signatures. The getter and updater are compared with the
generated entries for both committed state and attempted observations.

The host relation requires stored records to be canonical maps containing
both correctly tagged fields. The WASM getter checks the map tag, whereas
the typed model decodes both fields. The claim about host behavior does
not cover forged records, missing fields or extra map entries.

### Literal strings and diagnostics

`python3 lean/execution.py --hello FILE.wasm` and `--logging` check
the original Hello World and Logging modules. `CheckedText` evaluates
string literals, named arguments, ordered string vectors and diagnostic
requests directly from a checked entry table. Lean compares this table
with the reviewed signature, body and literal, and checks the full memory
image and metadata against the supplied bytes. `MemoryEntry.start` runs
the decoded tag guard, then passes the resulting locals to the existing
memory interpreter. The composed theorems equate the complete logical
computations, including the diagnostic observation.

The input word must represent the supplied logical string or symbol.
The guard checks its tag, not the production object table. The model
assumes successful host allocation, vector and string operations, and
diagnostic recording. It models the one aligned symbol store used by
Logging and does not establish general linear-memory correctness.

The [memory interpreter](../lean/WasmMemory.lean) checks one exported
function, one memory page, a single active data segment at offset zero
and the exact environment and function metadata. It covers a two-element
string vector built from a literal and a parameter, and a diagnostic
with a literal message and one symbol parameter. Lean checks the parsed
instructions, both immediate and object symbol tags, the string tag,
and agreement with the entry for all related logical arguments.

A string read must fit the initialized segment. The diagnostic stores
one logical value in an eight-byte slot, checks the page bound, and
requires the log import to read that slot without overlapping the message.
This assumes that storing and reading back a related symbol word preserves
its value. Host string allocation, vector operations and log requests
follow their logical specifications. The observation is the request,
not a guarantee that a network publishes diagnostics. The interpreter
does not model arbitrary memory aliases, growth or multiple stores.

For an authorization followed by a void child call with one address
argument, [the call reader](../lean/WasmMemoryCall.lean) resolves the
authorizer, target and argument independently from local indices. It
reads the long method symbol from the initialized segment and checks
the import sequence and signatures. Both address guards and the unit
receipt check have raw word execution proofs. The logical host supplies
authorization decisions and child replies, including rejections and
malformed returns. For `deep_contract_auth/a.soro`, the symbolic stack
in `WasmAuthorization` reconstructs the nested authorization and child
call from imports, locals and initialized memory. It checks the current
address, both destinations, method names, argument order and empty
subtree. `authorizeCalls` records the grant before dispatch. This assumes
canonical host map ordering, faithful current-address lookup and the
modeled host rules for consuming pending authorizations.

The certificate for `deep_contract_auth/b.soro`
does not assume the caller or the child passes authorization.

### Collection expressions

The [collection checker](../lean/WasmData.lean) covers a single export
returning an expression over `Bytes`, `Vec<u32>`, `Map<u32,u32>` and
`u32`. It resolves imports by module, name and arity. It checks parameter
guards, indexed loads, tagged constants, function metadata and the result
guard after vector access. A [typed source evaluator](../lean/CheckedData.lean.in)
evaluates expressions over logical arguments without stack positions or
temporary locals. Lean checks the result type of every operation, including
the difference between a digest and arbitrary bytes. The
[entry proof](../lean/DataCertificate.lean.in) proves equality of the
generated entry and this source evaluation, then equality with execution
of recovered actions on a logical operand stack. It checks order,
results and rollback for reads, updates, lengths, slices, concatenation,
`vec` literals of `u32` elements, vector membership, index search and
option presence, map insertion, deletion and keys,
SHA-256 and Keccak-256.

This interpretation assumes related, well-formed host objects, sorted
unique map keys, valid `u32` elements, sufficient allocation and size
limits, and imports implementing the corresponding Lean operations.
It does not prove the host implementation of hashing or model forged
object handles. Nested element types are outside this fragment.

For `lookup`, the checker tracks the locals holding the map, key and
default, including nested lookups. It checks the `map_has` branch,
`map_get` arguments, fallback and result guard. The default is evaluated
before the membership test: a failing default aborts even on a hit.

## What Lean establishes for host operations

For example, the following entry may reject after an attempted write.
Its committed state on failure must still be the input state.

```text
contract Vault {
    error Zero = 7
    persistent balance[Address]: u32
    pub fn put(who: Address, next: u32) -> u32 {
        auth who for (next)
        write balance[who] = next
        check next > 0 else Zero
        emit(topics: ['credit', who], data: next)
        return read_or(balance[who], 0)
    }
}
```

The host checker covers modules with multiple public and private functions.
Parameters are `u32`, with an optional `Address`, `Bytes` or `bool` in the first position and
an optional `Bytes32` in the second. A sole `Bytes32` argument is also
supported. Results are `u32`, void or one of
the recoverable call results described below.
The checker supports sequences of
ordinary and scoped authorization, writes, deletes, TTL extensions,
raw events, upgrades and comparison checks with traps or contract errors.
Storage holds `u32` at short symbol keys, optionally indexed by the address.
An unindexed `bool` cell also supports writes from the first argument and
`read_or` returns with a literal default. The decoder checks the `has`,
`get` and `write` imports, key and durability, and the tag check on
returned storage values. The entry guard accepts only the words 0 and 1.
Both exports of `examples/pause/pause.soro` use this path.
Numeric cells may also use a one-element vector containing a short
symbol. The decoder distinguishes that vector from the symbol alone
and checks the durability independently. Literal `i32` writes recover
the tag and interpret the payload as signed two's complement. The
`ttl` example combines these writes with persistent, instance and
temporary extensions. Expiry, archival, renewal limits and the coupled
instance/code lifetime follow the shared `renew` and `renewInstance`
host model.

An address parameter can initialize an unindexed address cell. The
stored-authority path checks a required read, address tag validation,
authorization of the loaded local and an optional migration that keeps
an existing destination or defaults to that same authorized value.
The `upgrade` examples exercise this path, including a one-argument
hash length check and the host upgrade request. Their certificates
apply to each version separately; the host model supplies the code
registry and the authorization decision.

For `examples/deployer/deployer.soro` the parameter list records both
`Bytes32` arguments and a `Vec<Val>` separately. The decoder resolves the
current-contract and deployment imports, recovers the hash and salt
local indices in order, and checks that the constructor arguments come
from the vector slot. The entry theorem compares the deployment request,
returned address, errors, attempted observations and committed world
for every modeled host reply. The host supplies the current identity,
address derivation and constructor execution.

The `simple_account` and `ml_dsa_account` examples check a fixed-length
public key write, with an optional absence check, and a key read that
traps on absence. The verifier checks the key, payload and signature
lengths, vector tag, operand order and the resolved Ed25519 or ML-DSA-65
import. ML-DSA-65 also requires creation of an empty context. The proof
preserves the verification request and modeled host reply, including
failure and rollback. Cryptographic correctness and the platform's
choice of authentication payload are host assumptions.

For `simple_account`, the corpus check additionally runs
`AccountTransitions` on the exact parsed module. It executes both
exports on `WasmExecution`, deriving their request trees for arbitrary
argument words and proving that every reply path terminates or traps.
`AccountAgreement` uses the shared `play` operation to compare those
trees to the generated entries on ABI-valid inputs. The result is
conditional on per-import laws, not an implementation of cryptography:
length and vector operations must represent their logical values,
presence and fetch must share a stable owner lookup, a stored owner
must be 32 bytes, and writes and Ed25519 verification must implement
the corresponding logical host operations. Successful unit calls return
word 2. The host uses abstract handles, not production object indices.
Equality includes the uncommitted state and attempted trace on failure.
`CheckedBytes.invoke` independently interprets the typed table emitted by
`--checked-ir`: argument types, local lookups, absence check, write,
required read and verification arguments. `AccountSource` compares this
table with the reviewed one for both exports. `AccountArtifact.registration`
and `AccountArtifact.authentication` join those results to decoded execution.
The source and target use the same logical storage and verification
operations. Correspondence starts at the projected table, assuming faithful
extraction from the typed IR. The relation uses a single abstract handle
per byte string and assumes the supplied context word represents the
context vector (only the vector tag is inspected).

For `ml_dsa_account`, the same argument checks, vector-tag rule, typed
storage lookup and required-read branch lemmas apply with key length
1952 and signature length 3309. The decoded trace also constructs an
empty byte string and passes its handle as the fourth verification
operand. `ContextAgreement.Laws` assumes that the construction succeeds
and that the host implements the logical ML-DSA-65 request. Its constructor
writes without a prior absence check. Both signatures are modeled as
host decisions, including errors.

After the ordinary artifact replay, produce a self-contained proof for
either account with `python3 lean/composition.py --account FILE.wasm
--out account.lean` or `python3 lean/composition.py --ml-dsa FILE.wasm
--out account.lean`. Replay it with `lean -DwarningAsError=true account.lean`.

In `increment_with_pause` a required address read feeds a no-argument
child call. The decoder checks the method symbol, empty argument vector,
call import and boolean receipt guard. A true reply raises the decoded
contract error before the counter read, write and lifetime extension.
The entry equality also covers failure of the address read or child
invocation, checked arithmetic overflow and rollback on renewal failure.
`let` bindings can combine `read_or`, earlier locals, parameters and literals
using checked `u32` arithmetic. Effects can occur between bindings.
For a first `Bytes` argument, `len` and `byte_at` compose with arithmetic
in a straight-line term. Save a ledger read, branch or local call in an
earlier binding to use its result in that term.

`readBytes` takes a slice of decoded instructions, resolves imports and
arithmetic helpers, and checks live slots, tag conversions and scratch
indices. A second pass extracts logical stack operations. The Lean
theorem `bytes_correct` proves agreement between this stack program and
the typed byte expression for every starting stack and continuation.
`byte_agreement` connects the theorem to successful decoding. The enclosing
entry proof checks the order of reads and writes, attempted effects and
rollback. This assumes related host byte objects, a representable length
and the logical semantics of byte access and arithmetic helpers.

The regression `checked_bytes_arithmetic_and_storage_compose` takes the
four-byte count expression from `examples/privacy_pools/privacy_pools.soro`.
It certifies the extracted function and a storage accumulator using that
expression, not the surrounding privacy pool contract.

The `eth_abi` entry checks two computed byte lengths, distinguishing
an upper-bound trap from a lower-bound contract error. The decoder
recovers slice bounds, big-endian conversions and saved local indices
from the body. The final concatenation accepts only previously bound
word slots. `word_safe` bounds the 32-byte fold and every intermediate
subtraction in the overflow path. `wrapSum_correct` proves that a
successful sum or the fallback `y - (MAX - x) - 1` gives addition modulo
2²⁵⁶. This assumes the host's unsigned addition returns void precisely
on overflow, and its limb construction, subtraction, byte conversions
and concatenation implement their logical operations with sufficient
resources. The fallback instruction sequence is checked as a block.

A `u32` comparison can select an expression or a statement block, including
branch-local bindings and early returns. `read_or` evaluates its fallback
only on absence; `require` can trap or raise a contract error.
Operands include these values and small symbols. Returns may use the same
arithmetic, a `read_or` or an ordinary call to the address with `u32`
arguments and a `u32` response. Entries can also return `try call` as
`Option<u32>` or test its success with `is_some`. Rejected and failed
invocations yield absence; an unreadable success fails decoding.
Local calls may target single-expression
unary `u32` functions or a single-address reader with a literal fallback.
This excludes loops and pattern matching. For named events with short
symbol prefixes, no indexed fields and a single `u32` payload, Lean
reconstructs the XDR declaration separately from the emitted event call.
It includes function, event and event-field documentation in the binary
comparison. Parameter and error documentation remain unsupported.
For complete examples, try `soro build examples/counter/counter.soro --prove-translation`
or `soro build examples/events/events.soro --prove-translation`.

Every function has a descriptor at its original index. The certificate
checks the shared import and type tables, exports, function bodies, helper
indices and public specifications together. A local call uses the indexed
body without starting a new invocation. `transfer` includes a claim for
each function; a single unsupported function prevents certification.

[Guard execution](../lean/WasmGuards.lean) checks the raw prefix of
each exported body up to the first object-dependent check. For every
initial stack and local assignment, a wrong address, byte object or `u32` tag
in that prefix traps; passing all guards preserves the stack and locals
for the continuation. An address tag alone does not validate its handle.
For entries taking `Bytes32`, the prefix stops before `bytes_len`.

[WasmHost](../lean/WasmHost.lean) encodes a structured instruction witness
and checks the entire module, including compact import names, signatures,
call indices, guards, key encodings and error codes. `decodeBody` starts
at the parsed function index. It resolves the module's actual import names
and arities and expands `local.tee` into a save and reload. The witness
supplies block boundaries, the shape of terms and symbol preimages.
`requests` runs a symbolic stack over the decoded effect instructions,
including vector construction, and recovers the ordered import operands.
[WasmHost.faithful](../lean/WasmHostSound.lean) proves that converting
those requests to effects and back preserves each import and every
operand in order, for any symbol dictionary. This concerns the symbolic
stack; it does not prove the production host implements the effects.
`readChild` extracts the method word, argument order, call kind and
result-handling path from the decoded tail.
The control-flow tree keeps
branch-local slots out of scope at the join. Execution visits only the
selected arm and stops at a return or the first failure.

For each binding, `recover` checks the operand stack, distinguishing tagged
words from unpacked payloads, and resolves arithmetic helper indices.
It checks scratch allocation and rejects references to unsaved locals in
expressions. `fuse_correct` proves the `local.set`/`local.get` replacement
by `local.tee` preserves the stack and locals for any interpretation of the
remaining instructions. The read and arithmetic blocks use structured
semantics in the host proof.

[HostCertificate.transfer](../lean/HostCertificate.lean.in) checks that
executing this schedule and the return block agrees with the generated
entry for every logical input and initial state. It compares the complete
`step` result and attempted observations and proves rollback on failure.
The theorem assumes the host operations in `SoroHost` and `Operations.lean`,
including their authorization, TTL and transaction semantics. The entry
guards, typed returns, read and child-call blocks have trusted structured
semantics. Inputs must correspond to valid host objects; typed storage and
host cells must agree. Host object allocation and vector construction must
succeed. A child uses the same response hook on both sides. A user's hook
or authorization assumption does not establish how a real child or signer
will behave. `unmodeled` remains an incomplete outcome.

Run `cargo test --locked --test lean host_certificate -- --ignored` for
the host examples and rejection of changed storage keys and reordered
effects, including mutations that still pass WASM validation.

## Additional raw interpreter for the two exact sources

1. [WasmCalc.preservation](../lean/WasmCalc.lean) assumes byte equality with
   the module for the selected operation. The [certificate](../lean/CalcCertificate.lean.in)
   discharges that premise by kernel reduction on the **entire emitted file**,
   including export, lengths, environment and contract metadata. The machine
   executes the instruction bytes sliced out of that file. It has a separate
   `unsupported` outcome for unhandled code or exhausted interpreter fuel.
2. `CalcCertificate.binary` covers every pair of unsigned 64-bit words.
   Each low 32-bit field must be exactly 4; otherwise the function traps.
   The high halves are unsigned operands. The mathematical sum or difference
   outside `[0, 2^32)` traps, including subtraction that wraps at 64 bits.
   Every in-range result `n` returns `n * 2^32 + 4`. Thus the interpreter
   always finishes within 53 steps and cannot always trap.
3. `CalcCertificate.transfer` checks the generated `entry_calc` with the
   rollback-aware `step` used by contract proofs. For every state and pair of
   `u32` inputs it equates the pair of model and machine outcomes to the
   specified pair. Success changes only entry-frame bookkeeping; arithmetic
   failure preserves the initial state. Neither module imports host functions
   or has any means to change ledger state.

## Assumptions and limits

The trusted specification includes the source-to-operation mapping, the
generated model as the meaning of checked IR, the fixed module layout, ABI
and instruction semantics, and Lean's kernel. The checker rejects unexpected
axioms. The Rust parser, type checker, model generator and certificate assembly
are unverified. The theorem checks outputs of lowering and serialization;
it does not prove the Rust implementation correct. Execution on a network
assumes the protocol-30 host instantiates the checked module, dispatches
the same export with the same words, implements these instructions and provides
enough budget. The interpreter bound is not a Soroban fee estimate.
No cryptographic facts, external behavior or developer assumptions are
needed for this arithmetic fragment.

[WasmCert-Rocq](https://github.com/WasmCert/WasmCert-Coq) provides a broader
WASM 2.0 semantics with interpreter and instantiation soundness results.
[WasmCert-Isabelle](https://github.com/WasmCert/WasmCert-Isabelle) provides
type soundness and executable definitions. Either would require a connection
to Lean's entry semantics and a separate Soroban import model. The small
interpreter here has no mechanized refinement proof to either or to the
production VM.

For general preservation, related initial states must agree on typed ledger
entries, durability, expiration, installed code, call frames, credentials,
invocation and environment. The two executions must terminate under stated
resource bounds with matching encoded returns, contract errors or traps.
Compare ordered authorization trees, event and call traces (including failed
children), resulting storage, TTLs and upgrades, distinguishing attempted
effects from committed state after rollback. External responses must be
coupled on matching requests; developer-selected assumptions must hold
separately. These obligations, general control flow, arbitrary helpers and other ABI
types remain open in [#25](https://github.com/tomerweller/sorolang/issues/25).
