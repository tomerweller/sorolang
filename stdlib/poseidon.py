"""Regenerate the BLS12-381 width-three Poseidon tables from the pinned crate."""
from hashlib import sha256
from pathlib import Path
import re
import struct
import tarfile

root = Path(__file__).parent
crate = next((Path.home()/".cargo/registry/cache").glob("*/soroban-poseidon-28.0.0.crate"))
assert sha256(crate.read_bytes()).hexdigest() == "9d3c971964bbff3b7f716b251e3cd8caa71ab4fbe33aa8fc845570dcdbe97582"
with tarfile.open(crate) as archive:
    src = archive.extractfile("soroban-poseidon-28.0.0/src/poseidon/params.rs").read().decode()
    (root / "poseidon.LICENSE").write_bytes(archive.extractfile("soroban-poseidon-28.0.0/LICENSE").read())


def vector(values):
    # ScVal::Vec(Some(...)), followed by the vector's element count.
    return struct.pack(">III", 16, 1, len(values)) + b"".join(values)


for table, rows in (("mds", 3), ("rc", 64)):
    body = src.split(f"fn get_{table}_bls12_381_t_3(", 1)[1].split("\n}", 1)[0]
    words = [struct.pack(">I", 11) + bytes.fromhex(h) for h in re.findall(r"0x([a-fA-F0-9]{64})", body)]
    assert len(words) == rows * 3
    data = vector([vector(words[i:i+3]) for i in range(0, len(words), 3)])
    (root / f"poseidon-{table}.xdr").write_bytes(data)
