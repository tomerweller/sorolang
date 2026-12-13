use std::{env, fs, path::PathBuf, process::ExitCode};
fn run() -> Result<(), String> {
    let mut args = env::args().skip(1);
    let usage = "usage: soro <build|check|analyze|emit-lean> FILE.soro";
    let cmd = args.next().ok_or(usage)?;
    let path = PathBuf::from(args.next().ok_or(usage)?);
    if args.next().is_some()
        || !matches!(cmd.as_str(), "build" | "check" | "analyze" | "emit-lean")
        || path.extension().is_none_or(|e| e != "soro")
    {
        return Err(usage.into());
    }
    let src = fs::read_to_string(&path).map_err(|e| e.to_string())?;
    if cmd == "analyze" || cmd == "emit-lean" {
        let text = if cmd == "analyze" {
            soro::analyze(&src)
        } else {
            soro::emit_lean(&src)
        };
        print!(
            "{}",
            text.map_err(|msg| format!("{}:{msg}", path.display()))?
        );
        return Ok(());
    }
    let wasm = soro::compile(&src).map_err(|msg| format!("{}:{msg}", path.display()))?;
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
