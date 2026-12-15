use std::{env, fs, path::PathBuf, process::ExitCode};

const COMMANDS: &[(&str, &str)] = &[
    (
        "audit [FILE.soro] [--lock]",
        "Review possible effects and security concerns; optionally lock static effects.",
    ),
    ("new DIR", "Create a counter contract and a test."),
    ("check [FILE.soro]", "Compile without writing WASM."),
    (
        "check-translation [FILE.soro] --artifact FILE.wasm [--certificate FILE.lean] [--protocol 28|30]",
        "Replay a translation certificate without recompiling WASM.",
    ),
    (
        "check-interface [FILE.soro] --artifact FILE.wasm",
        "Check protocol-30 linkage, exports and metadata without recompiling WASM.",
    ),
    (
        "verify [FILE.soro] [--quick|--deep|--infer|--lock] [--seed N] [--cases N] [--reference WASM] [--artifact WASM] [--deployment XDR --contract-id ID] [--protocol 28|30]",
        "Run tests, generated traces, audit and proofs, or inspect/save a proof baseline.",
    ),
    (
        "test [FILE.soro]",
        "Run inline and companion tests on the local host.",
    ),
    (
        "build [FILE.soro] [--protocol 28|30] [--out FILE.wasm] [--prove-translation]",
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
        "emit-lean [FILE.soro] [--shared|--proofs|--checked-ir|--checked-export NAME]",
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
    let mut checked_ir = false;
    let mut checked_export = None;
    let mut proofs = false;
    let mut mode = None;
    let mut output = None;
    let mut prove_translation = false;
    let mut certificate = None;
    let mut protocol = None;
    let mut verify = soro::verification::Options::default();
    while let Some(arg) = args.next() {
        match arg.as_str() {
            "--quick" | "--deep" if cmd == "verify" && !verify.quick && !verify.deep => {
                verify.quick = arg == "--quick";
                verify.deep = arg == "--deep";
            }
            "--seed" if cmd == "verify" => {
                verify.seed = args.next().ok_or(usage)?.parse().map_err(|_| usage)?
            }
            "--cases" if cmd == "verify" => {
                let n = args.next().ok_or(usage)?.parse().map_err(|_| usage)?;
                if !(1..=10000).contains(&n) {
                    return Err("cases must be 1..10000".into());
                }
                verify.cases = Some(n);
            }
            "--reference" if cmd == "verify" => {
                verify.reference = Some(args.next().ok_or(usage)?.into())
            }
            "--artifact"
                if matches!(
                    cmd.as_str(),
                    "verify" | "check-translation" | "check-interface"
                ) && verify.artifact.is_none() =>
            {
                verify.artifact = Some(args.next().ok_or(usage)?.into())
            }
            "--certificate" if cmd == "check-translation" && certificate.is_none() => {
                certificate = Some(PathBuf::from(args.next().ok_or(usage)?))
            }
            "--deployment" if cmd == "verify" => {
                verify.deployment = Some(args.next().ok_or(usage)?.into())
            }
            "--contract-id" if cmd == "verify" => {
                verify.contract_id = Some(args.next().ok_or(usage)?)
            }
            "--lock" if cmd == "audit" && mode.is_none() => mode = Some(arg),
            "--infer" | "--lock" if cmd == "verify" && mode.is_none() => mode = Some(arg),
            "--shared" if cmd == "emit-lean" && !shared && !proofs && !checked_ir => shared = true,
            "--proofs" if cmd == "emit-lean" && !shared && !proofs && !checked_ir => proofs = true,
            "--checked-ir" if cmd == "emit-lean" && !shared && !proofs && !checked_ir => {
                checked_ir = true
            }
            "--checked-export" if cmd == "emit-lean" && !shared && !proofs && !checked_ir => {
                checked_ir = true;
                checked_export = Some(args.next().ok_or(usage)?);
            }
            "--protocol"
                if matches!(cmd.as_str(), "build" | "verify" | "check-translation")
                    && protocol.is_none() =>
            {
                let p: u32 = args.next().ok_or(usage)?.parse().map_err(|_| usage)?;
                if !matches!(p, 28 | 30) {
                    return Err("supported target protocols: 28, 30".into());
                }
                protocol = Some(p);
            }
            "--prove-translation" if cmd == "build" && !prove_translation => {
                prove_translation = true;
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
            | "check-translation"
            | "check-interface"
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
        verify.protocol = protocol;
        if verify.deployment.is_some() != verify.contract_id.is_some()
            || mode.is_some()
                && (verify.quick
                    || verify.deep
                    || verify.seed != 0
                    || verify.cases.is_some()
                    || verify.protocol.is_some()
                    || verify.deployment.is_some()
                    || verify.reference.is_some()
                    || verify.artifact.is_some())
        {
            return Err(usage.into());
        }
        let proof = || {
            let output = std::process::Command::new("python3")
                .args(["-c", include_str!("../lean/verify.py")])
                .arg(env::current_exe().map_err(|e| e.to_string())?)
                .arg(&path)
                .arg(mode.as_deref().unwrap_or("--infer"))
                .env(
                    "SORO_EXECUTION",
                    include_str!("../lean/Proofs/Execution.lean"),
                )
                .output()
                .map_err(|e| format!("cannot run python3: {e}"))?;
            if !output.status.success() {
                return Err(String::from_utf8_lossy(&output.stderr).into_owned());
            }
            String::from_utf8(output.stdout).map_err(|e| e.to_string())
        };
        if mode.is_some() {
            print!("{}", proof()?);
            return Ok(());
        }
        return soro::verification::verify(&path, &verify, proof);
    }
    if cmd == "test" {
        let count = soro::run_test_file(&path)?;
        println!("{count} tests passed");
        return Ok(());
    }
    let src = fs::read_to_string(&path).map_err(|e| e.to_string())?;
    let source = soro::Source::new(&src, path.parent().unwrap());
    if cmd == "check-interface" {
        let artifact = verify.artifact.ok_or(usage)?;
        let wasm = fs::read(&artifact).map_err(|e| format!("{}: {e}", artifact.display()))?;
        println!("{}", soro::verification::check_interface(&source, &wasm)?);
        return Ok(());
    }
    if cmd == "check-translation" {
        let artifact = verify.artifact.ok_or(usage)?;
        let certificate = certificate.unwrap_or_else(|| artifact.with_extension("wasm.lean"));
        let wasm = fs::read(&artifact).map_err(|e| format!("{}: {e}", artifact.display()))?;
        let proof = fs::read_to_string(&certificate)
            .map_err(|e| format!("{}: {e}", certificate.display()))?;
        let protocol = protocol.unwrap_or(30);
        soro::verification::check_translation(&source, protocol, &wasm, &proof)?;
        println!(
            "Translation checked: {} (protocol {protocol})",
            artifact.display()
        );
        return Ok(());
    }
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
        } else if let Some(name) = checked_export {
            source.emit_checked_export(&name)
        } else if checked_ir {
            source.emit_checked_ir()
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
    let protocol = protocol.unwrap_or(30);
    let (wasm, proof) = if prove_translation {
        soro::verification::compile_certified(&source, protocol)
            .map(|(wasm, proof)| (wasm, Some(proof)))
    } else {
        source.compile(protocol).map(|wasm| (wasm, None))
    }
    .map_err(|msg| format!("{}:{msg}", path.display()))?;
    if cmd == "build" {
        let out = output.unwrap_or_else(|| path.with_extension("wasm"));
        if let Some(proof) = proof {
            let certificate = out.with_extension("wasm.lean");
            fs::write(&certificate, proof).map_err(|e| e.to_string())?;
            println!("Translation checked: {}", certificate.display());
        }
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
