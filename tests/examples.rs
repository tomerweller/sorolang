#[test]
fn every_example_builds_reproducibly() {
    for file in std::fs::read_dir("examples").unwrap() {
        let path = file.unwrap().path();
        if path.extension().is_none_or(|ext| ext != "soro") {
            continue;
        }
        let src = std::fs::read_to_string(&path).unwrap();
        let wasm = soro::compile(&src).unwrap_or_else(|err| panic!("{}:{err}", path.display()));
        wasmparser::validate(&wasm).unwrap();
        assert_eq!(wasm, soro::compile(&src).unwrap());
    }
}
