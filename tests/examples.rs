#[path = "support/spec.rs"]
mod spec;
use spec::spec_entries;

#[test]
fn aquarius_router_publishes_both_pool_not_found_codes() {
    use soroban_env_host::xdr::ScSpecEntry;

    let source = soro::Source::new(
        include_str!("../examples/aquarius/liquidity_pool_router.soro"),
        std::path::Path::new("examples/aquarius"),
    );
    let wasm = source.compile().unwrap();
    let mut cases = vec![];
    for entry in spec_entries(&wasm) {
        if let ScSpecEntry::UdtErrorEnumV0(group) = entry {
            for case in group.cases.iter() {
                if case.name.as_slice() == b"PoolNotFound" {
                    cases.push((group.name.as_slice().to_vec(), case.value));
                }
            }
        }
    }
    cases.sort();
    assert_eq!(
        cases,
        [
            (b"LiquidityPoolRouterError".to_vec(), 301),
            (b"PoolError".to_vec(), 404),
        ]
    );
}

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
            let mut effects = entry.lines().nth(1).unwrap().to_owned();
            assert!(effects.starts_with("  may {"), "{entry}");
            // A storage name inside read(a, invoke, z) is not a dynamic call.
            while let Some(start) = effects.find('(') {
                let end = effects.find(')').unwrap();
                effects.replace_range(start..=end, "");
            }
            for (effect, site) in [
                ("read", "read "),
                ("write", "write "),
                ("delete", "delete "),
                ("auth", "auth "),
                ("call", "call "),
                ("try", "call "),
                ("invoke", "call interop::invoke "),
                ("ttl", "renew "),
                ("upgrade", "upgrade "),
            ] {
                if effects.split([' ', ',']).any(|word| word == effect) {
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
            source.guarantees().unwrap().methods.len(),
            "{}",
            path.display()
        );
        let wasm = source
            .compile()
            .unwrap_or_else(|err| panic!("{}:{err}", path.display()));
        wasmparser::validate(&wasm).unwrap();
        // Certora cannot translate an if that leaves a value on the stack.
        for payload in wasmparser::Parser::new(0).parse_all(&wasm) {
            if let wasmparser::Payload::CodeSectionEntry(body) = payload.unwrap() {
                for op in body.get_operators_reader().unwrap() {
                    if let wasmparser::Operator::If { blockty } = op.unwrap() {
                        assert_eq!(blockty, wasmparser::BlockType::Empty, "{}", path.display());
                    }
                }
            }
        }
        assert_eq!(wasm, source.compile().unwrap());
    }
}
