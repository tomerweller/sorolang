use super::*;
use std::path::{Path, PathBuf};

/// Import paths and source declarations shipped with the compiler.
pub const STANDARD: &[(&str, &str)] = &[
    (
        "stellar/token",
        include_str!("../../../../stdlib/stellar/token.soro"),
    ),
    (
        "stellar/sac_admin",
        include_str!("../../../../stdlib/stellar/sac_admin.soro"),
    ),
    (
        "stellar/auth",
        include_str!("../../../../stdlib/stellar/auth.soro"),
    ),
];

pub(super) struct Imports {
    packages: Option<PathBuf>,
    entry: PathBuf,
    active: Vec<PathBuf>,
    remaining_imports: usize,
    pub(super) sources: SourceMap,
}

impl Imports {
    pub(super) fn is_root(&self) -> bool {
        self.active.is_empty()
    }

    pub(super) fn new(dir: &Path, src: &str) -> Self {
        Self {
            packages: None,
            entry: dir.join("."),
            active: vec![],
            remaining_imports: 256,
            sources: SourceMap::new(src),
        }
    }

    // Resolve the package root once per entry point, never relative to a
    // dependency's own packages directory or the compiler installation.
    fn resolve(&mut self, dir: &Path, name: &str) -> std::io::Result<PathBuf> {
        let base = if name.starts_with("./") {
            dir
        } else {
            if self.packages.is_none() {
                let entry = self
                    .entry
                    .canonicalize()
                    .or_else(|_| std::path::absolute(&self.entry))?;
                self.packages = Some(
                    entry
                        .ancestors()
                        .map(|p| p.join("packages"))
                        .find(|p| p.is_dir())
                        .unwrap_or_else(|| entry.join("packages")),
                );
            }
            self.packages.as_deref().unwrap()
        };
        base.join(name).with_extension("soro").canonicalize()
    }
}

impl Parser<'_> {
    pub(super) fn import(
        &mut self,
        c: &mut Contract,
        imports: &mut Imports,
        dir: &Path,
        at: usize,
        module: Option<String>,
    ) -> Result<()> {
        let literal = self.token();
        let name = literal
            .strip_prefix('"')
            .and_then(|s| s.strip_suffix('"'))
            .ok_or_else(|| (at, "expected quoted import path".into()))?;
        self.pos += 1;
        let path = name.strip_prefix("./").unwrap_or(name);
        if path.split('/').any(|s| {
            s.is_empty()
                || !s
                    .bytes()
                    .all(|b| b.is_ascii_alphanumeric() || b == b'_' || b == b'-')
        }) {
            return Err((at, format!("invalid import path {literal}")));
        }
        let existing = if module.is_some() {
            self.need("(")?;
            let existing = self.eat("existing");
            self.need(")")?;
            existing
        } else {
            false
        };
        let builtin = name.starts_with("stellar/") || name.starts_with("std/");
        let file = if builtin {
            PathBuf::from(name)
        } else {
            imports
                .resolve(dir, name)
                .map_err(|e| (at, format!("cannot resolve {literal}: {e}")))?
        };
        if imports.active.contains(&file) {
            return Err((at, format!("circular import {literal}")));
        }
        if imports.active.len() >= 32 {
            return Err((at, "import nesting exceeds 32".into()));
        }
        // Declarations shared by two dependencies enter this scope once.
        // Aliased modules instead get one instance per alias.
        if module.is_none() && !c.imported.insert(file.clone()) {
            return Ok(());
        }
        // Depth alone doesn't bound branching trees of aliased modules.
        // Charge each instance before reading or descending into it.
        imports.remaining_imports = imports
            .remaining_imports
            .checked_sub(1)
            .ok_or_else(|| (at, "import expansion exceeds 256 imports".to_owned()))?;
        let text;
        let source = if builtin {
            STANDARD
                .iter()
                .find(|(key, _)| *key == name)
                .ok_or_else(|| (at, format!("unknown standard import {literal}")))?
                .1
        } else {
            text = std::fs::read_to_string(&file).map_err(|e| (at, format!("{literal}: {e}")))?;
            &text
        };
        let label = if builtin {
            name.to_owned()
        } else {
            format!("{name}.soro")
        };
        let base = imports.sources.add(label, source.to_owned(), at);
        let parent = file.parent().unwrap();
        imports.active.push(file.clone());
        let result = (|| {
            if let Some(alias) = module {
                let child = Parser::new_at(source, base)?.contract(imports, parent)?;
                if c.modules.insert(alias, (child, at, existing)).is_some() {
                    return Err((at, "duplicate module".into()));
                }
            } else {
                c.has_auth_context |= name == "stellar/auth";
                let mut parser = Parser::new_at(source, base)?;
                parser.members(c, imports, parent, None)?;
                if !parser.token().is_empty() {
                    return Err((
                        parser.at(),
                        "unexpected closing brace in imported declarations".into(),
                    ));
                }
            }
            Ok(())
        })();
        imports.active.pop();
        result
    }
}
