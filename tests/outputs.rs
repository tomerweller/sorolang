#[cfg(unix)]
#[test]
fn generated_files_never_truncate_the_source_through_an_alias() {
    use std::{fs, process::Command};
    let root = std::env::temp_dir().join(format!("soro-output-{}", std::process::id()));
    fs::create_dir(&root).unwrap();
    let input = root.join("main.soro");
    let source = "contract Example { pub fn value(n: u32) -> u32 { return n } }";
    fs::write(&input, source).unwrap();
    for (args, ext) in [
        (&["build"][..], "wasm"),
        (&["emit-certora"][..], "certora.wasm"),
        (&["audit", "--lock"][..], "audit.lock"),
    ] {
        let output = input.with_extension(ext);
        let run = || {
            Command::new(env!("CARGO_BIN_EXE_soro"))
                .current_dir(&root)
                .args(args)
                .output()
                .unwrap()
        };
        std::os::unix::fs::symlink("main.soro", &output).unwrap();
        assert!(!run().status.success());
        assert_eq!(fs::read_to_string(&input).unwrap(), source);
        fs::remove_file(&output).unwrap();
        fs::hard_link(&input, &output).unwrap();
        let result = run();
        assert!(result.status.success(), "{result:?}");
        assert_ne!(fs::read(output).unwrap(), source.as_bytes());
        assert_eq!(fs::read_to_string(&input).unwrap(), source);
    }
    let alias = root.join("alias.soro");
    let fmt = || {
        Command::new(env!("CARGO_BIN_EXE_soro"))
            .current_dir(&root)
            .args(["fmt", "alias.soro"])
            .output()
            .unwrap()
    };
    std::os::unix::fs::symlink("main.soro", &alias).unwrap();
    assert!(!fmt().status.success());
    fs::remove_file(&alias).unwrap();
    fs::hard_link(&input, &alias).unwrap();
    let result = fmt();
    assert!(result.status.success(), "{result:?}");
    assert_eq!(fs::read_to_string(alias).unwrap(), format!("{source}\n"));
    assert_eq!(fs::read_to_string(input).unwrap(), source);
    fs::remove_dir_all(root).unwrap();
}
