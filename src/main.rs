use std::{env, fs, path::PathBuf, process::ExitCode};
fn run() -> Result<(), String> {
    let mut args = env::args().skip(1);
    let usage = "usage: soro new DIR | soro lean-host | soro <build|check|test|fmt|analyze|emit-lean|lean-assumptions> [FILE.soro] [--shared (emit-lean only) | --protocol 28|30 (build only)]";
    let cmd = args.next().ok_or(usage)?;
    if cmd == "lean-host" && args.len() == 0 {
        print!("{}", soro::lean_host());
        return Ok(());
    }
    if cmd == "new" {
        let root = PathBuf::from(args.next().ok_or(usage)?);
        if args.next().is_some() {
            return Err(usage.into());
        }
        fs::create_dir(&root).map_err(|e| e.to_string())?;
        return fs::write(root.join("main.soro"),include_str!("../examples/counter.soro").to_owned()+
            "\ntest \"increments persist\" {\n    assert increment() == 1\n    assert increment() == 2\n}\n").map_err(|e|e.to_string());
    }
    let path = PathBuf::from(args.next().unwrap_or_else(|| "main.soro".into()));
    let option = args.next();
    let shared = option.as_deref() == Some("--shared") && cmd == "emit-lean";
    let protocol = match option.as_deref() {
        Some("--shared") if shared => 30,
        None => 30,
        Some("--protocol") if cmd == "build" => {
            args.next().ok_or(usage)?.parse().map_err(|_| usage)?
        }
        _ => return Err(usage.into()),
    };
    if args.next().is_some()
        || !matches!(
            cmd.as_str(),
            "build" | "check" | "analyze" | "emit-lean" | "lean-assumptions" | "fmt" | "test"
        )
        || path.extension().is_none_or(|e| e != "soro")
    {
        return Err(usage.into());
    }
    if cmd == "test" {
        let count = soro::run_test_file(&path)?;
        println!("{count} tests passed");
        return Ok(());
    }
    let src = fs::read_to_string(&path).map_err(|e| e.to_string())?;
    if cmd == "fmt" {
        let text = soro::format_source(&src)?;
        if text != src {
            fs::write(&path, text).map_err(|e| e.to_string())?
        }
        return Ok(());
    }
    if matches!(cmd.as_str(), "analyze" | "emit-lean" | "lean-assumptions") {
        let text = if cmd == "analyze" {
            soro::analyze(&src)
        } else if shared {
            soro::emit_shared_lean(&src)
        } else if cmd == "lean-assumptions" {
            soro::lean_assumptions(&src)
        } else {
            soro::emit_lean(&src)
        };
        print!(
            "{}",
            text.map_err(|msg| format!("{}:{msg}", path.display()))?
        );
        return Ok(());
    }
    let wasm = soro::compile_for_protocol(&src, protocol)
        .map_err(|msg| format!("{}:{msg}", path.display()))?;
    if cmd == "build" {
        let out = path.with_extension("wasm");
        fs::write(&out, &wasm).map_err(|e| e.to_string())?;
        println!("{} ({} bytes)", out.display(), wasm.len());
    }
    Ok(())
}
fn main() -> ExitCode {
    match run() {
        Ok(()) => ExitCode::SUCCESS,
        Err(e) => {
            eprintln!("{e}");
            ExitCode::FAILURE
        }
    }
}
