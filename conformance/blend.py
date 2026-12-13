"""Fetch the official optimized Blend v2.0.0 release artifacts, never rebuild HEAD."""
from hashlib import sha256
from pathlib import Path
from urllib.request import urlopen

out = Path("target/reference")
out.mkdir(parents=True, exist_ok=True)
base = "https://github.com/blend-capital/blend-contracts-v2/releases/download"
for name, digest in {
    "pool-factory": "31328050548831f63d2b72e37bcfd0bb7371b7907135755dbe09ed434d755ca9",
    "pool": "a41fc53d6753b6c04eb15b021c55052366a4c8e0e21bc72700f461264ec1350e",
    "backstop": "c1f4502a757e25c611f5a159bc1ab0eef64085adac6c68123dca66e87faffbc2",
}.items():
    dest = out / f"blend_{name.removeprefix('pool-')}.wasm"
    if dest.exists() and sha256(dest.read_bytes()).hexdigest() == digest:
        continue
    url = f"{base}/v2.0.0_{name}_cli22.0.1/{name}_v2.0.0.wasm"
    with urlopen(url, timeout=60) as response:
        data = response.read()
    if sha256(data).hexdigest() != digest:
        raise SystemExit(f"unexpected digest: {name}")
    dest.write_bytes(data)
