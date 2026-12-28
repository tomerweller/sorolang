"""Validate conformance/pins.json structure and digest formats."""
import re
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest

from adapters import sdk30
import oz_stock
import oz_upgrade
import paired_artifacts
import stock
import ultrahonk
import ultrahonk_evidence
from upstream import PINS, ROOT, SHA256, load_pins

HEX40 = re.compile(r"^[0-9a-f]{40}$")
HEX64 = re.compile(r"^[0-9a-f]{64}$")
EXPECTED_REPOS = {
    "stellar", "oz", "blend", "reflector", "governor",
    "soroswap", "aquarius", "pagebook", "nethermind",
}


class PinsManifest(unittest.TestCase):
    def test_builder_pins_require_exact_columns_and_digests(self):
        digest = "a" * 64
        for count in (1, 3):
            row = "pair" + f"\t{digest}" * count
            self.assertEqual(sdk30.pin_rows("# header\n" + row, "test", digests=count),
                             {"pair": [digest] * count})
            for bad in ("", "# header", row + "\n" + row, row[4:], row[:-1],
                        row + "f", row + "\t" + digest, row[:-1] + "g", row.upper()):
                with self.subTest(row=bad), self.assertRaisesRegex(SystemExit, "test:"):
                    sdk30.pin_rows(bad, "test", digests=count)

    def test_markers_bind_revision_and_sdk(self):
        with TemporaryDirectory() as tmp:
            path = Path(tmp) / "markers.txt"
            path.write_text("# release\ncase\trev\t20.5.0\t" + "b" * 64 + "\n")
            self.assertEqual(sdk30.pins(path, "rev", "20.5.0"), {"case": "b" * 64})
            for fields in (("wrong", "20.5.0"), ("rev", "22.0.6"), ()):
                with self.assertRaises(SystemExit):
                    sdk30.pins(path, *fields)

    def test_repos_and_sha256_formats(self):
        repos, digests = load_pins()
        self.assertEqual(set(repos), EXPECTED_REPOS)
        self.assertEqual(repos, PINS)
        self.assertEqual(digests, SHA256)
        for key, value in repos.items():
            self.assertIsInstance(value, tuple, key)
            self.assertEqual(len(value), 2, key)
            repo, rev = value
            self.assertIn("/", repo, key)
            self.assertRegex(rev, HEX40, key)
        self.assertTrue(digests)
        for key, digest in digests.items():
            self.assertRegex(digest, HEX64, key)

    def test_python_consumers_bind_to_manifest(self):
        self.assertEqual(stock.REVISION, PINS["stellar"][1])
        self.assertEqual(paired_artifacts.PAGEBOOK_REVISION, PINS["pagebook"][1])
        self.assertEqual(oz_upgrade.OZ, PINS["oz"][1])
        self.assertEqual(oz_upgrade.TAG, PINS["nethermind"][1])
        self.assertEqual(oz_upgrade.NEW, SHA256["ultrahonk_crate_0_1_1"])
        self.assertEqual(oz_upgrade.PROVENANCE_SHA256, SHA256["oz_verifier_provenance"])
        self.assertEqual(oz_stock.PINS["0.1.0"], SHA256["oz_verifier_0_1_0"])
        self.assertEqual(oz_stock.PINS["0.1.1"], SHA256["oz_verifier_0_1_1"])
        self.assertEqual(oz_stock.PINS["soro"], SHA256["oz_verifier_soro"])
        self.assertEqual(ultrahonk.REV, PINS["nethermind"][1])
        self.assertEqual(ultrahonk.WASM, SHA256["ultrahonk_reference"])
        self.assertEqual(ultrahonk_evidence.SORO, SHA256["ultrahonk_soro"])
        # OZ provenance serialization remains byte-for-byte pinned.
        self.assertTrue(oz_upgrade.provenance_bytes())
        # Aquarius calculator pin matches the marker inventory.
        markers = paired_artifacts.marker_hashes(ROOT / "conformance", "aquarius")
        self.assertEqual(markers["aquarius_calculator"], [SHA256["aquarius_calculator_sdk"]])
        for suite, case, pin in [
            ("aquarius", "aquarius_calculator", "aquarius_calculator_sdk30"),
            ("stellar", "privacy-pools/contract", "privacy_pools_sdk30"),
        ]:
            self.assertEqual(paired_artifacts.sdk_hashes(ROOT / "conformance", suite)[case],
                             [SHA256[pin]])
