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
        let wasm = soro::compile(&src).unwrap_or_else(|err| panic!("{}:{err}", path.display()));
        wasmparser::validate(&wasm).unwrap();
        assert_eq!(wasm, soro::compile(&src).unwrap());
    }
}
