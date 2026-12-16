"""Checks for Soroswap release inventories and crate disambiguators."""
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

import soroswap
import soroswap_rustc


class SoroswapReferences(unittest.TestCase):
    @patch("builtins.print")
    def test_verify_cached_inventories(self, _print):
        with TemporaryDirectory() as tmp:
            root = Path(tmp)
            rows, manifest = [], []
            for name in ("library", "token", "pair", "factory", "router"):
                case = f"soroswap_{name}"
                rows.append((case, f"{name}.soro", name))
                sdk = "22.0.3" if name == "library" else "20.2.0"
                lock = root / "contracts" / name / "Cargo.lock"
                lock.parent.mkdir(parents=True)
                lock.write_text(f'[[package]]\nname="soroban-sdk"\nversion="{sdk}"\n')
                manifest.append("\t".join([case, soroswap.PINS["soroswap"][1], sdk,
                                           sha256(lock.read_bytes()).hexdigest(),
                                           *(sha256(f"{case}:{p}".encode()).hexdigest()
                                             for p in soroswap.PROFILES)]))
            text = "\n".join(manifest)
            pins = soroswap.inputs(root, rows, text)
            with self.assertRaisesRegex(SystemExit, "pin"):
                soroswap.inputs(root, rows, text + "\n" + manifest[0])
            with self.assertRaisesRegex(SystemExit, "five"):
                soroswap.inputs(root, rows, "\n".join(manifest[1:]))
            lock.write_text(lock.read_text() + "\n")
            with self.assertRaisesRegex(SystemExit, "Cargo.lock"):
                soroswap.inputs(root, rows, text)
            with patch.object(soroswap.subprocess, "run") as validate:
                wasm = root / "first.wasm"
                wasm.write_bytes(b"soroswap_pair:legacy")
                with self.assertRaisesRegex(SystemExit, "expected"):
                    soroswap.verify(wasm, pins["soroswap_pair"]["first"])
                validate.assert_not_called()

    def test_wrapper_only_changes_named_local_crate_identity(self):
        args = ["rustc", "--crate-name", "soroswap_pair", "-C", "opt-level=z",
                "-C", "metadata=path", "--target", "wasm32v1-none"]
        for profile in soroswap.PROFILES:
            actual = soroswap_rustc.command(args.copy(), profile)
            self.assertNotEqual(actual[6], args[6])
            self.assertEqual(actual[:6] + actual[7:], args[:6] + args[7:])
        args[2] = "soroban_sdk"
        self.assertEqual(soroswap_rustc.command(args.copy(), "first"), args)
