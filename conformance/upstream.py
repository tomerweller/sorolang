"""Shared source pins and checkout checks for the comparison commands."""
from pathlib import Path
import subprocess

ROOT = Path(__file__).resolve().parents[1]
REFERENCE = ROOT / "target/reference"
REPOS = {
    "stellar": ("stellar/soroban-examples", "53536cff84f45f2a436f00afd3a9e7eb208cc783"),
    "oz": ("OpenZeppelin/stellar-contracts", "ddc327eb92d63709436da3a8455f641c2d5476c5"),
}


def verify_stellar(source):
    repo, revision = REPOS["stellar"]
    head = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=source, text=True)
    if head.strip() != revision:
        raise SystemExit(f"Expected {repo} at {revision}")
    subprocess.run(["git", "diff", "--exit-code", "HEAD"], cwd=source, check=True)
