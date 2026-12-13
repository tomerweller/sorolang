"""Shared source pins, checkout checks and source measurements."""
from pathlib import Path
import subprocess
import re
import os

ROOT = Path(__file__).resolve().parents[1]
REFERENCE = ROOT / "target/reference"
STELLAR_MODULES = """increment auth hello_world custom_types events errors ttl cross_contract/contract_a
cross_contract/contract_b atomic_swap token timelock atomic_multiswap liquidity_pool
deployer/contract deployer/deployer upgradeable_contract/old_contract
upgradeable_contract/new_contract account""".split()
REPOS = {
    "stellar": ("stellar/soroban-examples", "53536cff84f45f2a436f00afd3a9e7eb208cc783"),
    "oz": ("OpenZeppelin/stellar-contracts", "ddc327eb92d63709436da3a8455f641c2d5476c5"),
}
PINS = {**REPOS, "blend": ("blend-capital/blend-contracts-v2", "c19abee5b9be4f49e0cda9057e87d343e5dcc095")}


def ensure_source(key, source=None):
    default = {"stellar": "upstream", "blend": "blend-v2"}.get(key, key)
    source = Path(source) if source else Path(os.getenv(key.upper() + "_SOURCE", REFERENCE / default))
    repo, revision = PINS[key]
    if not source.exists():
        source.mkdir(parents=True, exist_ok=True)
        subprocess.run(["git", "init", "-q"], cwd=source, check=True)
        subprocess.run(["git", "remote", "add", "origin", f"https://github.com/{repo}.git"], cwd=source, check=True)
        subprocess.run(["git", "fetch", "--depth=1", "origin", revision], cwd=source, check=True)
        subprocess.run(["git", "checkout", "--detach", "-q", "FETCH_HEAD"], cwd=source, check=True)
    return source_tree(key, source)


def tool_stamp(*parts):
    rustc = subprocess.check_output(["rustc", "--version"], text=True).strip()
    stellar = subprocess.check_output(["stellar", "--version"], text=True).strip()
    return "\n".join([rustc, stellar, *map(str, parts)]) + "\n"


def source_tree(key, source=None):
    default = {"stellar": "upstream", "blend": "blend-v2"}.get(key, key)
    source = source or Path(os.getenv(key.upper() + "_SOURCE", REFERENCE / default))
    repo, revision = PINS[key]
    head = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=source, text=True)
    if head.strip() != revision:
        raise SystemExit(f"Expected {repo} at {revision}")
    subprocess.run(["git", "diff", "--exit-code", "HEAD"], cwd=source, check=True)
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
        # Preserve quoted URLs and comment markers inside strings.
        text = re.sub(r'"(?:\\.|[^"\\])*"|//[^\n]*|/\*.*?\*/',
                      lambda m: m[0] if m[0].startswith('"') else " ", text, flags=re.S)
        lines.extend(line for line in map(str.strip, text.splitlines()) if line not in excluded)
    if not lines:
        raise SystemExit("Missing contract source")
    return len(lines), len(re.findall(r'''"[^"]*"|'[A-Za-z_0-9]+'|\w+|::|->|=>|==|!=|>=|<=|\?\?|\S''', "\n".join(lines)))
