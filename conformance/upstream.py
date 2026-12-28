"""Shared source pins, checkout checks and source measurements."""
from functools import cache
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import re
import os
import tarfile
import tempfile

import scratch

ROOT = Path(__file__).resolve().parents[1]
REFERENCE = ROOT / "target/reference"


@cache
def cargo_executable(*args):
    """Build once per process. Ask Cargo for the path, including custom target directories."""
    output = subprocess.check_output(
        ["cargo", *args, "--locked", "-j2", "--quiet", "--message-format=json-render-diagnostics"],
        cwd=ROOT, text=True)
    path, = [m["executable"] for m in map(json.loads, output.splitlines()) if m.get("executable")]
    return Path(path)


def soro_cli():
    return cargo_executable("build", "--bin", "soro")


def compile_module(source, output=None):
    if output is None:
        output = source.with_suffix(".wasm")
    output.parent.mkdir(parents=True, exist_ok=True)
    subprocess.run([soro_cli(), "build", source, "--out", output], check=True, stdout=subprocess.DEVNULL)
    return output


def exports(path):
    wat = subprocess.check_output(["wasm-tools", "print", path], text=True)
    return set(re.findall(r'\(export "([^"]+)" \(func\b', wat))


STELLAR_PREFIX = "soroban-examples/"
STELLAR_MODULES = """increment auth hello_world custom_types events errors ttl cross_contract/contract_a
cross_contract/contract_b atomic_swap token timelock atomic_multiswap liquidity_pool
deployer/contract deployer/deployer upgradeable_contract/old_contract
upgradeable_contract/new_contract account""".split()
REPOS = ("stellar", "oz")
VOTES = "packages/governance/votes"


def _unique(pairs):
    result = {}
    for k, v in pairs:
        if k in result:
            raise ValueError(f"duplicate pin key: {k}")
        result[k] = v
    return result


def load_pins():
    data = json.loads((ROOT / "conformance/pins.json").read_text(), object_pairs_hook=_unique)
    return {k: tuple(v) for k, v in data["repos"].items()}, dict(data["sha256"])


PINS, SHA256 = load_pins()


def matched_sources(key):
    """Yield upstream crate names and Soro paths relative to examples/."""
    inventory = ROOT / "conformance" / f"{key}-tests.txt"
    for line in inventory.read_text().splitlines():
        if line.startswith(" "):
            continue
        case, source, _ = line.split("\t")
        if key == "stellar" and not source.startswith(STELLAR_PREFIX):
            raise SystemExit(f"{case}: unexpected Stellar example path: {source}")
        yield case, Path(source)


def source_path(key, source):
    default = {"stellar": "upstream", "oz": "oz", "blend": "blend-v2"}.get(key, f"{key}-{PINS[key][1]}")
    return Path(source or os.getenv(key.upper() + "_SOURCE", REFERENCE / default)).resolve()


def ensure_source(key, source=None):
    source = source_path(key, source)
    repo, revision = PINS[key]
    source.mkdir(parents=True, exist_ok=True)
    if not any(source.iterdir()):
        subprocess.run(["git", "init", "-q"], cwd=source, check=True)
    # Retry an interrupted initial fetch, but never reset an existing checkout.
    if (source / ".git").exists() and not any(p.name != ".git" for p in source.iterdir()):
        head = subprocess.run(["git", "rev-parse", "--verify", "--quiet", "HEAD"],
                              cwd=source, stdout=subprocess.DEVNULL)
        if head.returncode == 1 and not subprocess.check_output(["git", "ls-files"], cwd=source):
            subprocess.run(["git", "fetch", "--depth=1", f"https://github.com/{repo}.git", revision],
                           cwd=source, check=True)
            subprocess.run(["git", "checkout", "--detach", "-q", revision], cwd=source, check=True)
    return source_tree(key, source)


def extract_archive(key, tree, source=None):
    """Only export tracked files at the pin; callers can safely patch the copy."""
    source = ensure_source(key, source)
    with tempfile.TemporaryFile() as archive:
        subprocess.run(["git", "archive", PINS[key][1]], cwd=source, stdout=archive, check=True)
        archive.seek(0)
        with tarfile.open(fileobj=archive) as tar:
            tar.extractall(tree, filter=scratch.fresh)


def tool_stamp(builder, *parts, inputs=()):
    """A restored cache must match the local build scripts as well as the tools and pins."""
    rustc = subprocess.check_output(["rustc", "--version"], cwd=ROOT, text=True).strip()
    stellar = subprocess.check_output(["stellar", "--version"], cwd=ROOT, text=True).strip()
    header = "\n".join([rustc, stellar, *map(str, parts)]) + "\n"
    return artifact_stamp(header, [Path(builder), Path(__file__), Path(scratch.__file__), *inputs])


def artifact_stamp(stamp, files):
    """Bind each expected file to its bytes, in order."""
    return stamp + "".join(sha256(path.read_bytes()).hexdigest() + "\n" for path in files)


def cache_matches(stamp, inputs, outputs):
    try:
        return stamp.read_bytes() == artifact_stamp(inputs, outputs).encode()
    except FileNotFoundError:
        return False


def source_tree(key, source=None):
    source = source_path(key, source)
    repo, revision = PINS[key]
    if not (source / ".git").exists():
        raise SystemExit(f"{source}: expected a Git checkout of {repo}")
    head = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=source, text=True)
    if head.strip() != revision:
        raise SystemExit(f"Expected {repo} at {revision}")
    if subprocess.check_output(["git", "status", "--porcelain"], cwd=source):
        raise SystemExit(f"{source}: expected a clean checkout of {repo}")
    return source


def rust_sources(crate):
    return [p for p in (crate / "src").rglob("*.rs")
            if not p.name.startswith(("test", "proptest")) and "test" not in p.relative_to(crate).parts]


def source_size(paths):
    excluded = {"", "#[cfg(test)]", "mod test;", "mod tests;", "mod proptest;", "mod testutils;"}
    lines = []
    for path in paths:
        text = path.read_text()
        if path.suffix == ".rs":
            text = re.split(r"#\[cfg\(test\)\]\s*(?:pub )?mod tests? \{", text)[0]
            # Test-only imports and the token's raw allowance helper are not
            # in the deployed SDK contract. Match their pinned indentation.
            text = re.sub(r"(?m)^ *#\[cfg\(test\)\]\s*(?:pub )?use [^;]+;", "", text)
            text = re.sub(r"(?ms)^    #\[cfg\(test\)\]\s*pub fn get_allowance\(.*?^    \}", "", text)
        # Preserve quoted URLs and comment markers inside strings.
        text = re.sub(r'"(?:\\.|[^"\\])*"|//[^\n]*|/\*.*?\*/',
                      lambda m: m[0] if m[0].startswith('"') else " ", text, flags=re.S)
        lines.extend(line for line in map(str.strip, text.splitlines()) if line not in excluded)
    if not lines:
        raise SystemExit("Missing contract source")
    return len(lines), len(re.findall(r'''"[^"]*"|'[A-Za-z_0-9]+'|\w+|::|->|=>|==|!=|>=|<=|\?\?|\S''', "\n".join(lines)))
