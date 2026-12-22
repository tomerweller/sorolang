use std::{env, fs, path::PathBuf, process::ExitCode};
mod output;

const COMMANDS: &[(&str, &str)] = &[
    (
        "audit [FILE.soro] [--lock]",
        "Review possible effects and security concerns; optionally lock static effects.",
    ),
    ("new DIR", "Create a counter contract and a test."),
    ("check [FILE.soro]", "Compile without writing WASM."),
    (
        "verify [FILE.soro] [--quick|--deep|--infer|--lock] [--seed N] [--cases N] [--reference WASM] [--artifact WASM] [--deployment XDR --contract-id ID] [--protocol 28|30] [--bounded-i128]",
        "Host tests and audit with proofs unless --quick. --infer and --lock run proofs only. See soro --help verify.",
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
        "Reindent in place; compare WASM for buildable contracts, tokens otherwise.",
    ),
    (
        "analyze [FILE.soro]",
        "Print inferred effects, including effects inherited from helpers.",
    ),
    (
        "emit-certora [FILE.soro] [--protocol 28|30] [--out FILE.wasm]",
        "Write a Certora verification WASM bundle and print its rule summary.",
    ),
    (
        "--help [builtins|testing|verify|model]",
        "Show commands, built-ins, test helpers, verification profiles or prover limits.",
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
            Some("verify") => println!("{}", soro::verification::help()),
            Some("model") => {
                for (area, coverage) in soro::certora::MODEL_LIMITS {
                    println!("{area}\t{coverage}");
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
    let mut mode = None;
    let mut output = None;
    let mut protocol = None;
    let mut seed = None;
    let mut verify = soro::verification::Options::default();
    while let Some(arg) = args.next() {
        match arg.as_str() {
            "--quick" | "--deep" if cmd == "verify" && !verify.quick && !verify.deep => {
                verify.quick = arg == "--quick";
                verify.deep = arg == "--deep";
            }
            "--seed" if cmd == "verify" && seed.is_none() => {
                seed = Some(args.next().ok_or(usage)?.parse().map_err(|_| usage)?)
            }
            "--cases" if cmd == "verify" && verify.cases.is_none() => {
                let n = args.next().ok_or(usage)?.parse().map_err(|_| usage)?;
                if !(1..=soro::verification::MAX_CASES).contains(&n) {
                    return Err(format!(
                        "cases must be 1..{}",
                        soro::verification::MAX_CASES
                    ));
                }
                verify.cases = Some(n);
            }
            "--reference" if cmd == "verify" && verify.reference.is_none() => {
                verify.reference = Some(args.next().ok_or(usage)?.into())
            }
            "--artifact" if cmd == "verify" && verify.artifact.is_none() => {
                verify.artifact = Some(args.next().ok_or(usage)?.into())
            }
            "--deployment" if cmd == "verify" && verify.deployment.is_none() => {
                verify.deployment = Some(args.next().ok_or(usage)?.into())
            }
            "--contract-id" if cmd == "verify" && verify.contract_id.is_none() => {
                verify.contract_id = Some(args.next().ok_or(usage)?)
            }
            "--bounded-i128" if cmd == "verify" && !verify.accept_bounded_i128 => {
                verify.accept_bounded_i128 = true;
            }
            "--lock" if cmd == "audit" && mode.is_none() => mode = Some(arg),
            "--infer" | "--lock" if cmd == "verify" && mode.is_none() => mode = Some(arg),
            "--protocol"
                if matches!(cmd.as_str(), "build" | "verify" | "emit-certora")
                    && protocol.is_none() =>
            {
                let p: u32 = args.next().ok_or(usage)?.parse().map_err(|_| usage)?;
                if !matches!(p, 28 | 30) {
                    return Err("supported target protocols: 28, 30".into());
                }
                protocol = Some(p);
            }
            "--out" if matches!(cmd.as_str(), "build" | "emit-certora") && output.is_none() => {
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
        "build" | "check" | "analyze" | "audit" | "emit-certora" | "fmt" | "test" | "verify"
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
                    || seed.is_some()
                    || verify.cases.is_some()
                    || verify.deployment.is_some()
                    || verify.reference.is_some()
                    || verify.artifact.is_some())
        {
            return Err(usage.into());
        }
        if let Some(flag) = mode.as_deref() {
            let lock = soro::verification::infer_lock(
                &path,
                protocol,
                flag == "--lock",
                verify.accept_bounded_i128,
            )?;
            print!("{lock}");
            return Ok(());
        }
        if let Some(seed) = seed {
            verify.seed = seed;
        }
        return soro::verification::verify(&path, &verify);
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
            output::publish(&lock, baseline.as_bytes())?;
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
    if cmd == "analyze" {
        let text = source
            .analyze()
            .map_err(|msg| format!("{}:{msg}", path.display()))?;
        print!("{text}");
        return Ok(());
    }
    if cmd == "emit-certora" {
        let bundle = source
            .emit_certora(protocol.unwrap_or(30))
            .map_err(|msg| format!("{}:{msg}", path.display()))?;
        let out = output.unwrap_or_else(|| path.with_extension("certora.wasm"));
        output::publish(&out, bundle.wasm())?;
        println!(
            "{} ({} bytes, {} rules, {} skipped)",
            out.display(),
            bundle.wasm().len(),
            bundle.rules().len(),
            bundle.skipped().len()
        );
        print!("{}", soro::certora::assumptions(&bundle));
        return Ok(());
    }
    let wasm = source
        .compile(protocol.unwrap_or(30))
        .map_err(|msg| format!("{}:{msg}", path.display()))?;
    if cmd == "build" {
        let out = output.unwrap_or_else(|| path.with_extension("wasm"));
        output::publish(&out, &wasm)?;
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
