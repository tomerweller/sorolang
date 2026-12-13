//! Embed only declared package sources. No filesystem access during compilation
//! of a Soro contract, including when the CLI is installed outside this tree.
use std::{
    collections::{BTreeMap, BTreeSet},
    env, fs,
    path::PathBuf,
};

fn main() {
    println!("cargo:rerun-if-changed=packages");
    let mut dirs = fs::read_dir("packages")
        .unwrap()
        .map(|entry| entry.unwrap().path())
        .filter(|path| path.is_dir())
        .collect::<Vec<_>>();
    dirs.sort();
    let mut entries = String::from("&[\n");
    let mut names = BTreeSet::new();
    let mut interfaces = BTreeMap::new();
    for dir in dirs {
        let package = dir.file_name().unwrap().to_str().unwrap();
        let manifest = fs::read_to_string(dir.join("package.txt")).unwrap();
        for line in manifest.lines() {
            let line = line.split('#').next().unwrap().trim();
            if line.is_empty() {
                continue;
            }
            let fields = line.split_whitespace().collect::<Vec<_>>();
            let [kind, member, alias, file, options @ ..] = fields.as_slice() else {
                panic!("{package}: invalid package entry: {line}")
            };
            let module = match *kind {
                "module" => true,
                "use" => false,
                _ => panic!("{package}: unknown import kind {kind}"),
            };
            let path = format!("{package}/{member}");
            assert!(names.insert(path.clone()), "duplicate import {path}");
            assert!(names.insert(alias.to_string()), "duplicate alias {alias}");
            let source = dir.join(file);
            assert!(
                source
                    .canonicalize()
                    .unwrap()
                    .starts_with(dir.canonicalize().unwrap())
            );
            let file = format!("packages/{package}/{file}");
            let mut groups = Vec::new();
            for option in options {
                if let Some(group) = option.strip_prefix("interface-group=") {
                    assert!(!module && interfaces.insert(group.to_owned(), path.clone()).is_none());
                } else if *option != "fixed-keys" {
                    let (group, methods) =
                        option.split_once('=').expect("expected group=method,...");
                    assert!(
                        module
                            && (!methods.contains('*')
                                || methods == "*"
                                || methods.starts_with("*!"))
                    );
                    groups.push((group, methods));
                }
            }
            let fixed = options.contains(&"fixed-keys");
            entries.push_str(&format!(
                "Member {{ path: {path:?}, alias: {alias:?}, file: {file:?}, module: {module}, \
                 fixed_keys: {fixed}, groups: &{groups:?}, \
                 source: include_str!(concat!(env!(\"CARGO_MANIFEST_DIR\"), \"/\", {file:?})) }},\n"
            ));
        }
    }
    entries.push_str("];\n");
    fs::write(
        PathBuf::from(env::var_os("OUT_DIR").unwrap()).join("packages.rs"),
        format!("const MEMBERS: &[Member] = {entries}\nconst INTERFACE_GROUPS: &[(&str, &str)] = &{:?};", interfaces.into_iter().collect::<Vec<_>>()),
    )
    .unwrap();
}
