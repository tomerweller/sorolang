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
        let wasm = source
            .compile(30)
            .unwrap_or_else(|err| panic!("{}:{err}", path.display()));
        wasmparser::validate(&wasm).unwrap();
        assert_eq!(wasm, source.compile(30).unwrap());
    }
}
