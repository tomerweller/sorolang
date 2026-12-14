use std::{env, fs, path::PathBuf, process::ExitCode};

const COMMANDS: &[(&str, &str)] = &[
    (
        "audit [FILE.soro] [--lock]",
        "Review possible effects and security concerns; optionally lock static effects.",
    ),
    ("new DIR", "Create a counter contract and a test."),
    ("check [FILE.soro]", "Compile without writing WASM."),
    (
        "verify [FILE.soro] [--infer|--lock]",
        "Prove inferred and explicit guarantees; show or save a checked baseline.",
    ),
    (
        "test [FILE.soro]",
        "Run inline and companion tests on the local host.",
    ),
    (
        "build [FILE.soro] [--protocol 28|30] [--out FILE.wasm]",
        "Write a WASM module.",
    ),
    ("modules", "List built-in standard imports."),
    (
        "fmt [FILE.soro]",
        "Reindent in place after verifying identical compiled bytes.",
    ),
    (
        "analyze [FILE.soro]",
        "Print inferred effects, including effects inherited from helpers.",
    ),
    (
        "emit-lean [FILE.soro] [--shared|--proofs]",
        "Print a Lean model, optionally importing SoroHost.",
    ),
    ("lean-host", "Print the shared SoroHost module."),
    (
        "lean-assumptions [FILE.soro]",
        "List model dependencies and assumptions across all branches.",
    ),
    (
        "--help [builtins|testing]",
        "Show commands, compiler built-ins or test helpers.",
    ),
];
fn run() -> Result<(), String> {
    let mut args = env::args().skip(1);
    let usage = "usage: soro COMMAND [OPTIONS] (see soro --help)";
    let cmd = args.next().ok_or(usage)?;
    if cmd == "--help" && args.len() <= 1 {
        match args.next().as_deref() {
            None => {
                for (command, description) in COMMANDS {
                    println!("soro {command}\t{description}");
                }
            }
            Some("builtins") => {
                for signature in soro::builtin_signatures() {
                    println!("{signature}");
                }
            }
            Some("testing") => {
                for signature in soro::TEST_HELPERS {
                    println!("{signature}");
                }
            }
            _ => return Err(usage.into()),
        }
        return Ok(());
    }
    if cmd == "modules" && args.len() == 0 {
        for (name, _) in soro::STANDARD {
            println!("{name}");
        }
        return Ok(());
    }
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
        return fs::write(root.join("main.soro"), include_str!("template.soro"))
            .map_err(|e| e.to_string());
    }
    let mut path = None;
    let mut shared = false;
    let mut proofs = false;
    let mut mode = None;
    let mut output = None;
    let mut protocol = None;
    while let Some(arg) = args.next() {
        match arg.as_str() {
            "--lock" if cmd == "audit" && mode.is_none() => mode = Some(arg),
            "--infer" | "--lock" if cmd == "verify" && mode.is_none() => mode = Some(arg),
            "--shared" if cmd == "emit-lean" && !shared && !proofs => shared = true,
            "--proofs" if cmd == "emit-lean" && !shared && !proofs => proofs = true,
            "--protocol" if cmd == "build" && protocol.is_none() => {
                let p: u32 = args.next().ok_or(usage)?.parse().map_err(|_| usage)?;
                if !matches!(p, 28 | 30) {
                    return Err("supported target protocols: 28, 30".into());
                }
                protocol = Some(p);
            }
            "--out" if cmd == "build" && output.is_none() => {
                let out = PathBuf::from(args.next().ok_or(usage)?);
                if out.extension().is_none_or(|ext| ext != "wasm") {
                    return Err(usage.into());
                }
                output = Some(out);
            }
            other if !other.starts_with("--") && path.is_none() => {
                path = Some(PathBuf::from(other));
            }
            _ => return Err(usage.into()),
        }
    }
    let path = path.unwrap_or_else(|| PathBuf::from("main.soro"));
    if !matches!(
        cmd.as_str(),
        "build"
            | "check"
            | "analyze"
            | "audit"
            | "emit-lean"
            | "lean-assumptions"
            | "fmt"
            | "test"
            | "verify"
    ) || path.extension().is_none_or(|e| e != "soro")
    {
        return Err(usage.into());
    }
    if cmd == "verify" {
        let status = std::process::Command::new("python3")
            .args(["-c", include_str!("../lean/verify.py")])
            .arg(env::current_exe().map_err(|e| e.to_string())?)
            .arg(path)
            .arg(mode.as_deref().unwrap_or(""))
            .env(
                "SORO_EXECUTION",
                include_str!("../lean/Proofs/Execution.lean"),
            )
            .status()
            .map_err(|e| format!("cannot run python3: {e}"))?;
        return if status.success() {
            Ok(())
        } else {
            Err("not all obligations were checked".into())
        };
    }
    if cmd == "test" {
        let count = soro::run_test_file(&path)?;
        println!("{count} tests passed");
        return Ok(());
    }
    let src = fs::read_to_string(&path).map_err(|e| e.to_string())?;
    let source = soro::Source::new(&src, path.parent().unwrap());
    if cmd == "fmt" {
        let text = source
            .format()
            .map_err(|msg| format!("{}:{msg}", path.display()))?;
        if text != src {
            fs::write(&path, text).map_err(|e| e.to_string())?
        }
        return Ok(());
    }
    if cmd == "audit" {
        let (report, baseline) = source
            .audit_with_baseline()
            .map_err(|msg| format!("{}:{msg}", path.display()))?;
        print!("{report}");
        let lock = path.with_extension("audit.lock");
        if mode.is_some() {
            fs::write(&lock, baseline).map_err(|e| format!("{}: {e}", lock.display()))?;
            println!("Saved {}", lock.display());
        } else {
            match fs::read_to_string(&lock) {
                Ok(old) if old != baseline => {
                    let common = old
                        .lines()
                        .zip(baseline.lines())
                        .take_while(|(a, b)| a == b)
                        .count();
                    return Err(format!(
                        "{}:{}: static effects changed; review before audit --lock\n- {}\n+ {}",
                        lock.display(),
                        common + 1,
                        old.lines().nth(common).unwrap_or("<end>"),
                        baseline.lines().nth(common).unwrap_or("<end>")
                    ));
                }
                Err(e) if e.kind() != std::io::ErrorKind::NotFound => {
                    return Err(format!("{}: {e}", lock.display()));
                }
                _ => (),
            }
        }
        return Ok(());
    }
    if matches!(cmd.as_str(), "analyze" | "emit-lean" | "lean-assumptions") {
        let text = if cmd == "analyze" {
            source.analyze()
        } else if shared {
            source.emit_shared_lean()
        } else if proofs {
            source.emit_proofs()
        } else if cmd == "lean-assumptions" {
            source.lean_assumptions()
        } else {
            source.emit_lean()
        };
        print!(
            "{}",
            text.map_err(|msg| format!("{}:{msg}", path.display()))?
        );
        return Ok(());
    }
    let wasm = source
        .compile(protocol.unwrap_or(30))
        .map_err(|msg| format!("{}:{msg}", path.display()))?;
    if cmd == "build" {
        let out = output.unwrap_or_else(|| path.with_extension("wasm"));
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
