use soro::publish;
use soro::verification::{self, Deployment, Mode, Options};
use std::{env, fs, path::PathBuf, process::ExitCode};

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
            Some("verify") => println!("{}", verification::help()),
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
        let root = PathBuf::from(args.next().filter(|v| !v.starts_with("--")).ok_or(usage)?);
        if args.next().is_some() {
            return Err(usage.into());
        }
        fs::create_dir(&root).map_err(|e| e.to_string())?;
        return fs::write(root.join("main.soro"), include_str!("template.soro"))
            .map_err(|e| e.to_string());
    }
    let mut path = None;
    let mut write_lock = None;
    let mut output = None;
    let mut protocol = None;
    let mut seed = None;
    let mut deployment = None;
    let mut contract_id = None;
    let mut bounded = false;
    let mut host = None::<Options>;
    while let Some(arg) = args.next() {
        let mut value = || args.next().filter(|v| !v.starts_with("--")).ok_or(usage);
        match arg.as_str() {
            "--bounded-i128" if cmd == "verify" && !bounded => bounded = true,
            "--lock" if cmd == "audit" && write_lock.is_none() => write_lock = Some(true),
            "--infer" | "--lock" if cmd == "verify" && write_lock.is_none() && host.is_none() => {
                write_lock = Some(arg == "--lock")
            }
            "--protocol"
                if matches!(cmd.as_str(), "build" | "verify" | "emit-certora")
                    && protocol.is_none() =>
            {
                let p: u32 = value()?.parse().map_err(|_| usage)?;
                if cmd != "verify" {
                    soro::validate_protocol(p)?;
                }
                protocol = Some(p);
            }
            "--out" if matches!(cmd.as_str(), "build" | "emit-certora") && output.is_none() => {
                let out = PathBuf::from(value()?);
                if out.extension().is_none_or(|ext| ext != "wasm") {
                    return Err(usage.into());
                }
                output = Some(out);
            }
            other if !other.starts_with("--") && path.is_none() => {
                path = Some(PathBuf::from(other));
            }
            flag if cmd == "verify" && write_lock.is_none() => {
                let options = host.get_or_insert_default();
                match flag {
                    "--quick" if options.mode == Mode::Default => options.mode = Mode::Quick,
                    "--deep" if options.mode == Mode::Default => options.mode = Mode::Deep,
                    "--seed" if seed.is_none() => seed = Some(value()?.parse().map_err(|_| usage)?),
                    "--cases" if options.cases.is_none() => {
                        options.cases = Some(value()?.parse().map_err(|_| usage)?)
                    }
                    "--reference" if options.reference.is_none() => {
                        options.reference = Some(value()?.into())
                    }
                    "--artifact" if options.artifact.is_none() => {
                        options.artifact = Some(value()?.into())
                    }
                    "--deployment" if deployment.is_none() => deployment = Some(value()?),
                    "--contract-id" if contract_id.is_none() => contract_id = Some(value()?),
                    _ => return Err(usage.into()),
                }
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
        if let Some(write) = write_lock {
            let lock = verification::infer_lock(&path, protocol, write, bounded)?;
            print!("{lock}");
            return Ok(());
        }
        let mut verify = host.unwrap_or_default();
        verify.protocol = protocol;
        verify.accept_bounded_i128 = bounded;
        verify.deployment = match (deployment, contract_id) {
            (None, None) => None,
            (Some(path), Some(id)) => Some(Deployment::new(path, &id)?),
            _ => return Err("--deployment and --contract-id must be supplied together".into()),
        };
        if let Some(seed) = seed {
            verify.seed = seed;
        }
        return verification::verify(&path, &verify);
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
            publish(&path, text.as_bytes())?
        }
        return Ok(());
    }
    if cmd == "audit" {
        let (report, baseline) = source
            .audit_with_baseline()
            .map_err(|msg| format!("{}:{msg}", path.display()))?;
        print!("{report}");
        let lock = path.with_extension("audit.lock");
        if write_lock == Some(true) {
            publish(&lock, baseline.as_bytes())?;
            println!("Saved {}", lock.display());
        } else {
            verification::check_audit_lock(&lock, &baseline)?;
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
            .emit_certora(protocol.unwrap_or(soro::DEFAULT_PROTOCOL))
            .map_err(|msg| format!("{}:{msg}", path.display()))?;
        let out = output.unwrap_or_else(|| path.with_extension("certora.wasm"));
        publish(&out, bundle.wasm())?;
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
        .compile(protocol.unwrap_or(soro::DEFAULT_PROTOCOL))
        .map_err(|msg| format!("{}:{msg}", path.display()))?;
    if cmd == "build" {
        let out = output.unwrap_or_else(|| path.with_extension("wasm"));
        publish(&out, &wasm)?;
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
