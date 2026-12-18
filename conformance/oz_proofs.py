"""Generate only missing OZ witnesses/proofs, using locally pinned tools and CRS."""
import json
import os
from pathlib import Path
import re
import shutil

from oz_upgrade import OUT, check, digest, run

HOME = OUT / "tools/home"
NARGO = HOME / ".nargo/bin/nargo"
BB = HOME / ".bb/bb"
SOURCE = OUT / "0.1.0/packages/confidential/circuits"
WORK = OUT / "circuits-work"
DERIVE = OUT / "derive"
NAMES = ("register", "withdraw", "transfer", "set_spender", "spender_transfer", "clawback")
KECCAK = ("--oracle_hash", "keccak")
ENV = dict(os.environ, HOME=str(HOME), RAYON_NUM_THREADS="2", HARDWARE_CONCURRENCY="2")


def noir(*args, cwd=WORK):
    return run(NARGO, *args, cwd=cwd, env=ENV)


def bb(cmd, *args):
    print(run(BB, cmd, "-s", "ultra_honk", "-c", HOME / ".bb-crs", *args,
              cwd=WORK, env=ENV).decode(), flush=True)


def inputs():
    lib = DERIVE / "lib"
    log = DERIVE / "inputs.log"
    helper = Path(__file__).with_name("oz_witness.nr").read_bytes()
    if not lib.exists():
        shutil.copytree(SOURCE / "lib", lib)
        with (lib / "src/lib.nr").open("ab") as f:
            f.write(b"\n" + helper)
    check((lib / "src/lib.nr").read_bytes() ==
          (SOURCE / "lib/src/lib.nr").read_bytes() + b"\n" + helper, "stale helper")
    if not log.exists():
        log.write_bytes(noir("test", "token_witnesses", "--show-output", cwd=lib))
    arrays = re.findall(r"^(\w+)\n\[(0x[0-9a-f, x]+)\]$", log.read_text(), re.M)
    check(len(arrays) == 8, "unexpected Noir output")
    return {name: [int(x, 0) for x in fields.split(", ")] for name, fields in arrays}


def keys(name, acir):
    default = WORK / "gen" / name
    keccak = WORK / "gen" / f"{name}_keccak"
    if not default.exists():
        default.mkdir(parents=True)
        bb("write_vk", "-b", acir, "-o", default, "--output_format", "bytes_and_fields")
        raw = (default / "vk").read_bytes()
        check(len(raw) == 1764, "unexpected raw VK format")
        (default / f"{name}.vk.bin").write_bytes(raw[:32] + raw[36:])
    if not keccak.exists():
        keccak.mkdir()
        bb("write_vk", "-b", acir, "-o", keccak, *KECCAK)
    for path, suffix in [(keccak / "vk", "bin"), (default / f"{name}.vk.bin", "bin"),
                         (default / "vk_fields.json", "json")]:
        check(path.read_bytes() == (SOURCE / f"vks/{name}.vk.{suffix}").read_bytes(),
              f"VK drift: {path}")
        digest(path)
    return keccak / "vk"


def prove(name, token):
    package = f"circuit_{name}"
    acir = WORK / "target" / f"{package}.json"
    if not acir.exists():
        noir("compile", "--package", package)
    vk = keys(name, acir)
    params = json.loads(acir.read_text())["abi"]["parameters"]
    globals_ = dict(re.findall(r"global (\w+): Field =\s*(\w+);",
                               (SOURCE / name / "src/tests.nr").read_text()))
    aliases = {"k_aud": "K_AUD_SCALAR", "escrowed_dvk_r_x": "R_E_X"}
    fixture = [int(globals_[aliases.get(k, k.lstrip("_").upper())], 0)
               for k in (p["name"] for p in params)]
    cases = {f"{name}_fixture": fixture, f"{name}_token": token[f"{name}_token"]}
    if name == "register":
        cases["register_operator"] = token["register_operator"]
    for case, values in cases.items():
        fields = list(zip(params, values, strict=True))
        expected = b"".join(v.to_bytes(32, "big") for p, v in fields if p["visibility"] == "public")
        data = "".join(f'{p["name"]} = "{hex(v)}"\n' for p, v in fields)
        path = WORK / name / f"{case}.toml"
        if not path.exists():
            path.write_text(data)
        check(path.read_text() == data, f"input drift: {case}")
        out = WORK / "proofs" / case
        witness = WORK / "target" / f"{case}.gz"
        if not out.exists():
            if not witness.exists():
                noir("execute", "--package", package, "-p", case, case)
            out.mkdir(parents=True)
            bb("prove", "-b", acir, "-w", witness, "-o", out, *KECCAK)
        bb("verify", "-k", vk, "-p", out / "proof", "-i", out / "public_inputs", *KECCAK)
        check((out / "public_inputs").read_bytes() == expected, f"PI drift: {case}")
        check((out / "proof").stat().st_size == 14592, f"proof size: {case}")
        for file in (path, witness, out / "proof", out / "public_inputs"):
            digest(file)
        for file in ("public_inputs", "proof"):
            published = Path(__file__).with_name("oz-fixtures") / "proofs" / case / file
            check(published.read_bytes() == (out / file).read_bytes(), f"fixture drift: {case}/{file}")


if __name__ == "__main__":
    for path, pin in [
        (NARGO, "4180b2790f32cf02149e996338950800f17f7de4083f62c06d8f70829978ad80"),
        (BB, "547ff6910b4c93b29ea9efffdfc36a6c9d59299a62f4251aa6f1ccb01421a164"),
        (HOME / ".bb-crs/bn254_g1.dat", "8d53953450cd6e90a945837d4982981513e2f44db7b20fd477f104b041be304d"),
        (HOME / ".bb-crs/bn254_g2.dat", "01797bfc4de5a96f0e516a9ea4537d18786dc30cb991aca4274c95822b69c32f"),
    ]:
        check(digest(path) == pin, "tool or CRS mismatch")
    if not WORK.exists():
        shutil.copytree(SOURCE, WORK)
    DERIVE.mkdir(exist_ok=True)
    token = inputs()
    for name in NAMES:
        prove(name, token)
