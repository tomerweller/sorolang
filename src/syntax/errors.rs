use super::*;

// Store only qualified identities. A short name is a lookup, never a
// declaration: importing a second enum can make it ambiguous.
#[derive(Default, Clone)]
pub struct Errors {
    cases: BTreeMap<String, (u32, bool)>,
}

impl Errors {
    pub(super) fn declare(&mut self, group: Option<&str>, name: &str, code: u32) -> bool {
        let key = format!("{}.{name}", group.unwrap_or("Error"));
        for (id, &(other, grouped)) in &self.cases {
            let (owner, case) = id.split_once('.').unwrap();
            if case == name {
                // The default namespace must remain usable without a
                // qualifier. Identical SDK cases may share a runtime code.
                if id == &key
                    || !grouped
                    || group.is_none()
                    || (other != code && (owner == "Error" || group == Some("Error")))
                {
                    return false;
                }
            } else if other == code {
                return false;
            }
        }
        self.cases.insert(key, (code, group.is_some()));
        true
    }

    pub(super) fn merge(&mut self, source: Self, at: usize) -> Result<()> {
        for (id, (code, grouped)) in source.cases {
            if self.cases.get(&id) == Some(&(code, grouped)) {
                continue;
            }
            let (group, case) = id.split_once('.').unwrap();
            if !self.declare(grouped.then_some(group), case, code) {
                return Err((at, "error collision".into()));
            }
        }
        Ok(())
    }

    pub fn standalone(&self) -> impl Iterator<Item = &str> {
        self.cases
            .iter()
            .filter(|(_, (_, grouped))| !grouped)
            .map(|(id, _)| id.strip_prefix("Error.").unwrap())
    }

    pub fn resolve(&self, name: &str) -> std::result::Result<Option<(&str, &u32)>, String> {
        if name.contains('.') {
            return Ok(self
                .cases
                .get_key_value(name)
                .map(|(id, (code, _))| (id.as_str(), code)));
        }
        let mut found = None;
        for (id, (code, _)) in &self.cases {
            if id.split_once('.').unwrap().1 == name {
                if let Some((previous, old)) = found
                    && old != code
                {
                    return Err(format!(
                        "ambiguous error `{name}`; use `{previous}` or `{id}`"
                    ));
                }
                found = Some((id.as_str(), code));
            }
        }
        Ok(found)
    }

    // Lowering and policy fingerprints only consume checked references.
    pub fn get(&self, name: &str) -> Option<&u32> {
        self.resolve(name).ok().flatten().map(|(_, code)| code)
    }
}
