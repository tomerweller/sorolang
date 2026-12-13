//! Run native Soro cases without a checkout of either upstream project.
use std::{collections::BTreeMap, path::Path};

const STELLAR: &str = concat!(
    include_str!("../conformance/stellar-tests.txt"),
    include_str!("../conformance/stellar-library-tests.txt")
);
const OZ: &str = include_str!("../conformance/oz-tests.txt");

fn suites(inventory: &str) -> BTreeMap<&str, Vec<String>> {
    let mut suites = BTreeMap::<_, Vec<String>>::new();
    let mut case = "";
    let mut source = "";
    let mut remaining = 0;
    for line in inventory.lines() {
        if let Some(test) = line.strip_prefix("  ") {
            assert!(remaining > 0, "unexpected test: {test}");
            remaining -= 1;
            let test = test.trim_end_matches(" - should panic");
            suites
                .entry(source)
                .or_default()
                .push(format!("{case}::{test}"));
        } else {
            assert_eq!(remaining, 0, "incomplete inventory for {case}");
            let fields: Vec<_> = line.split('\t').collect();
            match fields.as_slice() {
                [_, "PENDING"] | [_, _, "dependency"] => continue,
                [name, file, count] => {
                    case = name;
                    source = file;
                    remaining = count.parse::<usize>().unwrap();
                }
                _ => panic!("invalid inventory row: {line}"),
            }
        }
    }
    assert_eq!(remaining, 0);
    assert!(!suites.is_empty());
    suites
}

fn replay(inventory: &str) {
    for (file, mut expected) in suites(inventory) {
        let path = Path::new("examples").join(file);
        let mut actual = soro::run_named_tests(&path).unwrap_or_else(|e| panic!("{file}: {e}"));
        // Local regressions run alongside the imported cases but have no SDK counterpart.
        actual.retain(|name| !name.starts_with("local::"));
        expected.sort();
        actual.sort();
        assert_eq!(actual, expected, "{file}");
    }
}

#[test]
fn stellar() {
    replay(STELLAR);
}

#[test]
fn openzeppelin() {
    replay(OZ);
}

// Local suites need no upstream inventory, but must still run in CI.
#[test]
fn local_companions() {
    let mut dirs = vec![Path::new("examples").to_owned()];
    let imported: std::collections::BTreeSet<_> = suites(STELLAR)
        .into_keys()
        .chain(suites(OZ).into_keys())
        .map(|file| Path::new("examples").join(file))
        .collect();
    while let Some(dir) = dirs.pop() {
        for entry in std::fs::read_dir(dir).unwrap() {
            let path = entry.unwrap().path();
            if path.is_dir() {
                dirs.push(path);
            } else if path.to_string_lossy().ends_with(".test.soro") {
                let contract = path.with_extension("").with_extension("soro");
                assert!(contract.is_file(), "orphan test: {}", path.display());
                if !imported.contains(&contract) {
                    soro::run_test_file(&contract)
                        .unwrap_or_else(|err| panic!("{}: {err}", path.display()));
                }
            }
        }
    }
}
