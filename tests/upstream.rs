//! Run native Soro cases without a checkout of either upstream project.
use std::{collections::BTreeMap, path::Path};

fn replay(inventory: &str) {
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
    for (file, mut expected) in suites {
        let path = Path::new("examples").join(file);
        let mut actual = soro::run_named_tests(&path).unwrap_or_else(|e| panic!("{file}: {e}"));
        expected.sort();
        actual.sort();
        assert_eq!(actual, expected, "{file}");
    }
}

#[test]
fn stellar() {
    replay(concat!(
        include_str!("../conformance/stellar-tests.txt"),
        include_str!("../conformance/stellar-library-tests.txt")
    ));
}

#[test]
fn openzeppelin() {
    replay(include_str!("../conformance/oz-tests.txt"));
}
