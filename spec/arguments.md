# Public argument validation

Before executing the first statement of a public function, the compiled
contract must validate every argument against its declared ABI type. This
includes constructor arguments, unused parameters and fields that the
function never reads. A failed check rejects the invocation. The host
must commit no storage changes or contract events from a rejected call.

Validity is defined recursively:

* Scalars use their Soroban representations. Fixed-length byte strings must
  have the declared length. `Any` accepts any host value.
* An option accepts void or a valid value of its inner type.
* A named record uses symbol keys. Check every declared field against its
  type. If the contract uses the type in a storage index, comparison, map
  key or collection search, require exactly the declared keys. This applies
  to nested record types and to all validations of those types in the
  contract. Otherwise use Soroban sparse unpacking: omitted fields yield
  void and unrecognized symbol keys are ignored.
* Tuples and positional structs require a vector of the declared length
  with valid values at each position.
* A numeric enum accepts only its declared `u32` values. A symbolic enum
  or union requires a vector beginning with a declared case symbol, followed
  by exactly the fields of that case, in order. Validate each payload field.
* Vectors and maps require the corresponding host object. Validation stops
  at that boundary. Element checks happen on access. A tuple or union uses
  a vector as its encoding but follows the fixed-shape rules above.

Validation retains the original host values, including extra fields on
records that permit sparse unpacking.
It does not normalize sparse maps, migrate previously stored values, or
enforce business rules. Use `unpack` to read omitted optional record fields
as void. A direct map lookup still requires a present key.

See [compiler conformance tests](../tests/contract.rs) and the
[paired host measurements](../conformance/README.md).
