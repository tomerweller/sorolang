use super::*;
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
pub fn option_inner(t: &str) -> Option<&str> {
    t.strip_prefix("Option<")?.strip_suffix('>')
}
// Inferred tuples can contain maps or tuples with commas of their own.
pub fn tuple_fields(t: &str) -> Option<impl Iterator<Item = &str>> {
    let fields = t.strip_prefix("Tuple<")?.strip_suffix('>')?;
    let mut depth = 0;
    Some(
        fields
            .split(move |ch| {
                match ch {
                    '<' => depth += 1,
                    '>' => depth -= 1,
                    _ => {}
                }
                ch == ',' && depth == 0
            })
            .filter(|field| !field.is_empty()),
    )
}
pub(super) fn reserved(n: &str) -> bool {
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
pub(super) fn option_element(c: &Contract, t: &str) -> bool {
    matches!(t, "Address" | "u32" | "i128" | "Symbol" | "String" | "bool")
        || c.records.contains_key(t)
        || byte_length(t).is_some()
        || element(t).is_some_and(|item| element(item).is_none() && valid_type(c, item))
}
pub fn builtin_type(t: &str) -> bool {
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
            | "Bytes"
            | "Val"
            | "Pair"
            | "AddressAmount"
    ) || byte_length(t).is_some()
        || (!t.starts_with("Map<") && map_types(t).is_some())
}
pub(super) fn valid_type(c: &Contract, t: &str) -> bool {
    let valid_element = |t: &str| {
        let inner = element(t).or_else(|| option_inner(t)).unwrap_or(t);
        let t = element(inner).unwrap_or(inner);
        builtin_type(t)
            || c.records.contains_key(t)
            || c.enums.contains_key(t)
            || c.schemas.contains_key(t)
    };
    match tuple_fields(t) {
        Some(mut fields) => fields.all(valid_element),
        None if t.starts_with("Map<") => map_types(t).is_some_and(|(k, v)| {
            k != "Unit" && v != "Unit" && valid_element(k) && valid_element(v)
        }),
        None => valid_element(t),
    }
}
