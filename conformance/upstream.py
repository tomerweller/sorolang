"""Shared source pins, checkout checks and source measurements."""
from hashlib import sha256
from pathlib import Path
import subprocess
import re
import os
import tarfile
import tempfile

ROOT = Path(__file__).resolve().parents[1]
REFERENCE = ROOT / "target/reference"


def exports(path):
    wat = subprocess.check_output(["wasm-tools", "print", path], text=True)
    return set(re.findall(r'\(export "([^"]+)" \(func\b', wat))


STELLAR_PREFIX = "soroban-examples/"
STELLAR_MODULES = """increment auth hello_world custom_types events errors ttl cross_contract/contract_a
cross_contract/contract_b atomic_swap token timelock atomic_multiswap liquidity_pool
deployer/contract deployer/deployer upgradeable_contract/old_contract
upgradeable_contract/new_contract account""".split()
REPOS = ("stellar", "oz")
PINS = {
    "stellar": ("stellar/soroban-examples", "53536cff84f45f2a436f00afd3a9e7eb208cc783"),
    "oz": ("OpenZeppelin/stellar-contracts", "ddc327eb92d63709436da3a8455f641c2d5476c5"),
    "blend": ("blend-capital/blend-contracts-v2", "c19abee5b9be4f49e0cda9057e87d343e5dcc095"),
    "reflector": ("reflector-network/reflector-contract", "b006d297ac1a11dbf97de5f74b9e45dac1acb14a"),
    "governor": ("script3/soroban-governor", "a2ac6de81055be5bd13e31f922c9546309bfdb8a"),
    "soroswap": ("soroswap/core", "2adfed2e30cdc37a9d783509be3f89c84b7a1186"),
    "aquarius": ("PositiveSecurity/aquarius-cantina-fv", "bd6edf6a5015f392d5d43d65b78b32af5f7583d8"),
}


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


def extract_archive(key, tree):
    """Only export tracked files at the pin; callers can safely patch the copy."""
    source = ensure_source(key)
    with tempfile.TemporaryFile() as archive:
        subprocess.run(["git", "archive", PINS[key][1]], cwd=source, stdout=archive, check=True)
        archive.seek(0)
        with tarfile.open(fileobj=archive) as tar:
            tar.extractall(tree, filter="data")


def tool_stamp(*parts):
    rustc = subprocess.check_output(["rustc", "--version"], cwd=ROOT, text=True).strip()
    stellar = subprocess.check_output(["stellar", "--version"], cwd=ROOT, text=True).strip()
    return "\n".join([rustc, stellar, *map(str, parts)]) + "\n"


def artifact_stamp(inputs, outputs):
    """Bind each expected output to its bytes, including the order of cases."""
    return inputs + "".join(sha256(path.read_bytes()).hexdigest() + "\n" for path in outputs)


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
