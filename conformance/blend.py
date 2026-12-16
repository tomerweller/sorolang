"""Fetch the official optimized Blend v2.0.0 release artifacts, never rebuild HEAD."""
from hashlib import sha256
from pathlib import Path
from urllib.request import urlopen

from upstream import PINS, REFERENCE as out

out.mkdir(parents=True, exist_ok=True)
base = f"https://github.com/{PINS['blend'][0]}/releases/download"
pins = {}
for row in Path(__file__).with_name("blend-markers.txt").read_text().splitlines():
    if row.startswith("#"):
        continue
    case, revision, sdk, digest = row.split("\t")
    if case in pins or revision != PINS["blend"][1] or sdk != "22.0.7":
        raise SystemExit(f"invalid Blend pin: {case}")
    pins[case] = digest
if pins.keys() != {"blend/factory", "blend/pool", "blend/backstop"}:
    raise SystemExit("unexpected Blend release inventory")
for case, digest in pins.items():
    module = case.removeprefix("blend/")
    name = "pool-factory" if module == "factory" else module
    dest = out / f"blend_{module}.wasm"
    if dest.exists() and sha256(dest.read_bytes()).hexdigest() == digest:
        continue
    url = f"{base}/v2.0.0_{name}_cli22.0.1/{name}_v2.0.0.wasm"
    with urlopen(url, timeout=60) as response:
        data = response.read()
    if sha256(data).hexdigest() != digest:
        raise SystemExit(f"unexpected digest: {name}")
    dest.write_bytes(data)
