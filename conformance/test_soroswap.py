"""Checks for Soroswap release inventories and crate disambiguators."""
from hashlib import sha256
import json
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

import soroswap
import soroswap_rustc
from check_soroswap import CREATE, compare, frozen_limits


class SoroswapCosts(unittest.TestCase):
    def test_rejects_a_single_increased_quote_ceiling(self):
        data = Path(__file__).with_name("soroswap-limits.json").read_bytes()
        expected = frozen_limits(data)
        key = 'PAIRED soroswap_library "quote" #1 quote'
        old = json.dumps(expected[key]).encode()
        expected[key][0] += 1
        new = json.dumps(expected[key]).encode()
        changed = data.replace(json.dumps(key).encode() + b": " + old,
                               json.dumps(key).encode() + b": " + new, 1)
        # Only the quote CPU ceiling changed. All operation keys, dimensions,
        # remaining metrics and the independent create_pair ceiling are intact.
        self.assertEqual(json.loads(changed), expected)
        with self.assertRaisesRegex(ValueError, "limits SHA-256"):
            frozen_limits(changed)

    def test_larger_shared_child_can_hide_rent_in_both_live_vectors(self):
        limits = json.loads(Path(__file__).with_name("soroswap-limits.json").read_text())[CREATE]
        self.assertEqual(limits[8], 156_656_608_785)
        drift = limits.copy()
        # Observed with a 127-byte increase in charged pair code size.
        drift[8] += 127 * (518_400 - 4095)
        with self.assertRaisesRegex(ValueError, "metric 8"):
            compare(CREATE, [(drift, drift)] * 3, limits)

    def test_every_inventory_and_cost_field_is_binding(self):
        limit = [10] * 16
        for i in range(16):
            for profile in range(3):
                sdk = limit.copy()
                sdk[i] -= 1
                rows = [(limit, limit)] * 3
                rows[profile] = (limit, sdk)
                with self.assertRaisesRegex(ValueError, f"metric {i}:"):
                    compare(CREATE, rows, limit)
                rows[profile] = (sdk, limit)
                with self.assertRaisesRegex(ValueError, "differ by inventory"):
                    compare(CREATE, rows, limit)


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
