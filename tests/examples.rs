#[test]
fn every_example_builds_reproducibly() {
    check_dir(std::path::Path::new("examples"));
}

fn check_dir(dir: &std::path::Path) {
    for file in std::fs::read_dir(dir).unwrap() {
        let path = file.unwrap().path();
        if path.is_dir() {
            check_dir(&path);
            continue;
        }
        if path.extension().is_none_or(|ext| ext != "soro") {
            continue;
        }
        if path.to_string_lossy().ends_with(".test.soro") {
            continue;
        }
        let src = std::fs::read_to_string(&path).unwrap();
        assert!(
            !src.lines().any(|line| line
                .trim_start()
                .strip_prefix("test")
                .is_some_and(|rest| rest.trim_start().starts_with('"'))),
            "{}: move inline tests to {} for discovery",
            path.display(),
            path.with_extension("test.soro").display()
        );
        let source = soro::Source::new(&src, dir);
        let review = source.audit().unwrap();
        assert!(!review.contains("partial_sites"), "{}", path.display());
        let mut entries = 0;
        for entry in review.split("\n\n").skip(1) {
            entries += 1;
            let effects = entry.lines().nth(1).unwrap();
            assert!(effects.starts_with("  may {"), "{entry}");
            for (effect, site) in [
                ("write(", "write "),
                ("delete(", "delete "),
                ("auth(", "auth "),
                ("call(", "call "),
                ("try(", "call "),
                ("ttl(", "renew "),
                ("upgrade", "upgrade "),
            ] {
                let present = if effect == "upgrade" {
                    effects.split([' ', ',']).any(|word| word == "upgrade")
                } else {
                    effects.contains(&format!(" {effect}"))
                };
                if present {
                    assert!(
                        entry.contains(&format!("\n  {site}")),
                        "{}: {entry}",
                        path.display()
                    );
                }
            }
        }
        assert_eq!(
            entries,
            source
                .emit_proofs()
                .unwrap()
                .matches("\ntheorem rollback_")
                .count(),
            "{}",
            path.display()
        );
        let wasm = source
            .compile(30)
            .unwrap_or_else(|err| panic!("{}:{err}", path.display()));
        wasmparser::validate(&wasm).unwrap();
        assert_eq!(wasm, source.compile(30).unwrap());
    }
}
