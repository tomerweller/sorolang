"""Reference cache regressions. Run with python3 -m unittest discover -s conformance."""
from contextlib import nullcontext
from hashlib import sha256
from io import BytesIO
import json
import os
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

import amm
import oz_upgrade as oz
import protocols
import replay
import votes
from adapters import sdk30
from upstream import ROOT, VOTES, artifact_stamp, cache_matches


class VotesCache(unittest.TestCase):
    def test_only_publish_both_verified_builds(self):
        root = Path(self.enterContext(TemporaryDirectory()))
        self.enterContext(patch.object(votes, "REFERENCE", root))
        dest = root / "matched" / VOTES
        dest.mkdir(parents=True)
        upstream, reference = dest / "upstream.wasm", dest / "reference.wasm"

        def extract(_, tree):
            (tree / "examples/fungible-votes/src").mkdir(parents=True)

        def build(_, tree, target):
            self.assertFalse(upstream.exists() or reference.exists())
            wasm = tree / "token.wasm"
            wasm.write_bytes(next(outputs))
            return wasm

        self.enterContext(patch.object(votes, "extract_archive", side_effect=extract))
        self.enterContext(patch.object(sdk30, "build_wasm", side_effect=build))
        self.enterContext(patch.object(sdk30, "test_host", return_value=nullcontext()))
        self.enterContext(patch.object(sdk30, "pins", return_value={VOTES: sha256(b"sdk").hexdigest()}))
        wrapper = root / "votes.rs"
        wrapper.touch()
        wrapper.with_suffix(".sha256").write_text(sha256(b"original").hexdigest())
        self.enterContext(patch.object(votes, "__file__", str(root / "votes.py")))
        for pair in [(b"bad",), (b"original", b"bad")]:
            upstream.write_bytes(b"stale")
            reference.write_bytes(b"stale")
            outputs = iter(pair)
            with self.assertRaisesRegex(SystemExit, "digest"):
                votes.build()
            self.assertFalse(upstream.exists() or reference.exists())
        outputs = iter([b"original", b"sdk"])
        votes.build()
        self.assertEqual((upstream.read_bytes(), reference.read_bytes()), (b"original", b"sdk"))


class VerifierCache(unittest.TestCase):
    def setUp(self):
        root = Path(self.enterContext(TemporaryDirectory()))
        self.enterContext(patch.object(oz, "OUT", root / "retained"))
        self.enterContext(patch.object(oz, "ensure_source", return_value=root))
        self.enterContext(patch.object(oz, "run", side_effect=lambda cmd, *_: {
            "rustc": b"rustc 1.95.0 (test)", "stellar": b"stellar 30.0.1 (test)",
            "git": oz.TAG.encode(),
        }[cmd]))
        self.index = b"\n".join(json.dumps(dict(vers=v, cksum=h, yanked=y)).encode()
                                for v, h, y in [(oz.HISTORICAL, oz.OLD, True),
                                                (oz.CANONICAL, oz.NEW, False)])
        self.fetch = self.enterContext(patch.object(oz, "urlopen", side_effect=lambda *_args, **_kw:
                                                   BytesIO(self.index)))

        def build(repo, version, output):
            (output / version).mkdir()
            (output / version / "result").write_text("new")
            if version == oz.HISTORICAL:
                (output / "integration").mkdir()
            else:
                (output / "upgrade.patch").write_text("verified")

        self.build = self.enterContext(patch.object(oz, "build", side_effect=build))
        self.adopt = self.enterContext(patch.object(oz, "adopt"))

    def test_local_tools_can_precede_the_first_build(self):
        tool = oz.OUT / "tools/prover"
        tool.parent.mkdir(parents=True)
        tool.write_text("installed")
        oz.prepare()
        oz.prepare()
        self.assertEqual(self.build.call_count, 2)
        self.assertEqual(tool.read_text(), "installed")
        self.adopt.assert_called_with(oz.OUT.parent, oz.OUT)

    def test_rebuild_refreshes_verified_outputs_and_registry_only(self):
        oz.prepare()
        tools = oz.OUT / "tools"
        tools.mkdir()
        for version in oz.WASM:
            (oz.OUT / version / "result").write_text("old")
        oz.prepare()
        self.assertEqual(self.build.call_count, 2)
        self.fetch.assert_called_once()
        self.index += b"\n"
        oz.prepare(rebuild=True)
        self.assertEqual(self.fetch.call_count, 2)
        self.assertEqual((oz.OUT / "registry.jsonl").read_bytes(), self.index)
        self.assertTrue(tools.is_dir())
        for version in oz.WASM:
            self.assertEqual((oz.OUT / version / "result").read_text(), "new")

    def test_rejected_rebuild_preserves_retained_outputs(self):
        oz.prepare()
        saved = oz.OUT / oz.CANONICAL / "result"
        saved.write_text("old")
        self.adopt.side_effect = SystemExit("bad source")
        with self.assertRaisesRegex(SystemExit, "bad source"):
            oz.prepare(rebuild=True)
        self.assertEqual(saved.read_text(), "old")
        original = self.index
        self.index = b""
        with self.assertRaisesRegex(SystemExit, "review registry"):
            oz.prepare(rebuild=True)
        self.assertEqual((oz.OUT / "registry.jsonl").read_bytes(), original)

    def test_install_failure_rolls_back_previous_renames(self):
        oz.prepare()
        rename = Path.rename
        for version in oz.WASM:
            (oz.OUT / version / "result").write_text("old")

        def interrupt(path, dest):
            if dest == oz.OUT / oz.CANONICAL and path.parent.name == "next":
                raise OSError("rename failed")
            return rename(path, dest)

        with patch.object(Path, "rename", interrupt), self.assertRaisesRegex(OSError, "rename failed"):
            oz.prepare(rebuild=True)
        for version in oz.WASM:
            self.assertEqual((oz.OUT / version / "result").read_text(), "old")


class ReferenceCache(unittest.TestCase):
    def test_locked_release_flags_and_paths_are_independent_of_shell_flags(self):
        with TemporaryDirectory() as tmp:
            target = Path(tmp) / "target"
            for home, expected in [("", Path.home() / ".cargo"), (tmp, Path(tmp))]:
                with patch.dict(os.environ, CARGO_HOME=home, RUSTFLAGS="ambient",
                                CARGO_BUILD_RUSTFLAGS="ambient", CARGO_ENCODED_RUSTFLAGS="ambient"):
                    self.assertEqual(sdk30.cargo_home(), expected.resolve())
                    env = sdk30.release_env(target, flags=["--cap-lints=warn"],
                                            remap=[(sdk30.cargo_home(), "/cargo"), (tmp, "/project")])
                    self.assertEqual(env["CARGO_HOME"], str(expected.resolve()))
                    self.assertEqual(env["CARGO_ENCODED_RUSTFLAGS"].split("\x1f"), [
                        "--cap-lints=warn", f"--remap-path-prefix={expected.resolve()}=/cargo",
                        f"--remap-path-prefix={tmp}=/project"])
                    self.assertEqual(env["CARGO_BUILD_BUILD_DIR"], str(target))
                    self.assertEqual(env["CARGO_TARGET_DIR"], str(target))
                    self.assertNotIn("RUSTFLAGS", env)
                    self.assertNotIn("CARGO_BUILD_RUSTFLAGS", env)
                    self.assertNotIn("CARGO_ENCODED_RUSTFLAGS", sdk30.release_env(target))

    def test_sdk_rewrite_only_changes_the_math_helpers_sdk_dependency(self):
        text = '[package]\nversion = "22.0.1"\n[dependencies.soroban-sdk]\nversion = "22.0.1"\n'
        self.assertEqual(sdk30.sdk_manifest(text), text.rsplit('"22.0.1"', 1)[0] + '"=30.0.0"\n')

    def test_choose_the_verified_crate_across_registry_indexes(self):
        with TemporaryDirectory() as tmp, patch.dict(os.environ, CARGO_HOME=tmp):
            cache = Path(tmp) / "registry/cache"
            digest = sha256(b"locked").hexdigest()
            for index, data in [("git", b"other"), ("sparse", b"locked"), ("mirror", b"locked")]:
                path = cache / index / "package-1.2.3.crate"
                path.parent.mkdir(parents=True)
                path.write_bytes(data)
            self.assertEqual(sdk30.cached_crate("package", "1.2.3", digest).read_bytes(), b"locked")
            with self.assertRaisesRegex(SystemExit, "package-1.2.3.crate"):
                sdk30.cached_crate("package", "1.2.3", "f" * 64)

    def test_migration_inventory_rejects_missing_and_unexpected_cases(self):
        for bad in ("alloc", "privacy-pools/contract"):
            original = sdk30.pins(ROOT / "conformance/stellar-upstream.txt")
            matched = sdk30.pins(ROOT / "conformance/stellar-sdk30.txt")
            if bad in matched:
                del matched[bad]
            else:
                matched[bad] = "a" * 64
            with patch.object(sdk30, "pins", side_effect=[original, matched]), \
                    self.assertRaisesRegex(SystemExit, "migration inventory"):
                replay.reference_cache("stellar")

    def test_v1_graph_restores_original_on_build_failure(self):
        with TemporaryDirectory() as tmp:
            tree = Path(tmp)
            case = "examples/upgradeable/v1"
            crate = tree / case
            crate.mkdir(parents=True)
            files = {
                tree / "Cargo.lock": "package = []\n",
                tree / "Cargo.toml": 'soroban-sdk = "28"\n',
                crate / "Cargo.toml": 'soroban-sdk = { version = "=26.1.0", features = ["experimental_spec_shaking_v2"] }\n',
            }
            for path, text in files.items():
                path.write_text(text)
            with self.assertRaisesRegex(RuntimeError, "build failed"):
                with replay.sdk_graph(tree, case):
                    for manifest in (tree / "Cargo.toml", crate / "Cargo.toml"):
                        self.assertIn('"=30.0.0"', manifest.read_text())
                        self.assertNotIn("experimental_spec_shaking_v2", manifest.read_text())
                    sdk30.require_test_host(tree / "Cargo.lock")
                    raise RuntimeError("build failed")
            for path, text in files.items():
                self.assertEqual(path.read_text(), text)

    def test_matched_pins_cover_exact_migrations(self):
        with patch.object(replay, "tool_stamp", return_value="current\n"):
            for suite in ("oz", "stellar"):
                _, _, outputs, upstream, matched = replay.reference_cache(suite)
                self.assertEqual(upstream.keys(), matched.keys())
                self.assertEqual(len(outputs), len(replay.CASES[suite]) + len(upstream))
                self.assertTrue(all(upstream[c] != matched[c] for c in matched))
        self.assertEqual(sdk30.pins(ROOT / "conformance/oz-upstream.txt")[replay.oz_upgrade.CASE],
                         replay.oz_upgrade.WASM[replay.oz_upgrade.CANONICAL])
        self.assertIn(VOTES, sdk30.pins(ROOT / "conformance/oz-sdk30.txt"))
        self.assertNotIn("alloc", sdk30.pins(ROOT / "conformance/stellar-sdk30.txt"))

    def test_changed_builder_invalidates_replayed_references(self):
        with TemporaryDirectory() as tmp, patch("upstream.subprocess.check_output", return_value="tool"):
            builder = Path(tmp) / "replay.py"
            with patch.object(replay, "__file__", str(builder)):
                builder.write_text("original")
                before = replay.reference_cache("stellar")[1]
                builder.write_text("updated")
                self.assertNotEqual(before, replay.reference_cache("stellar")[1])

    def test_matched_cache_rejects_a_restamped_role_swap(self):
        with TemporaryDirectory() as tmp:
            root = Path(tmp)
            stamp = root / ".stamp-oz"
            case = "examples/upgradeable/v1"
            (root / case).mkdir(parents=True)
            outputs = [root / case / f"{name}.wasm" for name in ("reference", "upstream")]
            for path in outputs:
                path.write_bytes(path.name.encode())
            matched, upstream = [{case: sha256(p.read_bytes()).hexdigest()} for p in outputs]
            args = stamp, "current\n", outputs, upstream, matched
            stamp.write_text(artifact_stamp(args[1], outputs))
            self.assertTrue(replay.references_cached(*args))
            outputs[0].write_bytes(outputs[1].read_bytes())
            self.assertFalse(replay.references_cached(*args))
            stamp.write_text(artifact_stamp(args[1], outputs))
            with self.assertRaisesRegex(SystemExit, "digest"):
                replay.references_cached(*args)

    def test_aquarius_pins_reject_restamped_substitution_and_changed_lock(self):
        with TemporaryDirectory() as tmp, patch.object(amm, "REFERENCE", Path(tmp)), \
                patch.object(amm, "ROOT", Path(tmp)), \
                patch.object(amm, "ensure_source", return_value=Path(tmp)), \
                patch.object(amm, "tool_stamp", return_value="current\n"), \
                patch.object(amm, "extract_archive"), \
                patch.object(amm, "build_contracts") as rebuild, patch("builtins.print"):
            root = Path(tmp)
            lock = root / "Cargo.lock"
            lock.write_text('[[package]]\nname="soroban-sdk"\nversion="22.0.6"\nchecksum="test"\n')
            cases = [f"aquarius_{i}" for i in range(10)]
            conf = root / "conformance"
            conf.mkdir()
            (conf / "amm-tests.txt").write_text("".join(f"{c} example artifact\n" for c in cases))
            pins = conf / "aquarius-markers.txt"
            pins.write_text("".join(
                f"{c}\t{amm.PINS['aquarius'][1]}\t22.0.6\t{sha256(c.encode()).hexdigest()}\n"
                for c in cases))

            (conf / "aquarius-sdk30.txt").write_text("".join(
                f"{c}\t{sha256(('sdk30-' + c).encode()).hexdigest()}\n" for c in cases))

            def cache(case, data, filename="upstream.wasm"):
                wasm = root / "matched" / case / filename
                wasm.parent.mkdir(parents=True, exist_ok=True)
                wasm.write_bytes(data)
                wasm.with_suffix(".revision").write_text(artifact_stamp(f"current\n{wasm.stem}\n{case}\n", [wasm]))

            for case in cases:
                cache(case, case.encode())
                cache(case, ("sdk30-" + case).encode(), "reference.wasm")
            with patch.object(amm, "AQUARIUS_LOCK", sha256(lock.read_bytes()).hexdigest()):
                amm.build("aquarius")
                cache(cases[0], cases[1].encode())
                with self.assertRaisesRegex(SystemExit, "aquarius-markers"):
                    amm.build("aquarius")
                cache(cases[0], cases[0].encode())
                cache(cases[0], cases[0].encode(), "reference.wasm")
                with self.assertRaisesRegex(SystemExit, "aquarius-sdk30"):
                    amm.build("aquarius")
                cache(cases[0], ("sdk30-" + cases[0]).encode(), "reference.wasm")
                rebuild.assert_not_called()
                # A wrong build must not stamp even the correct prefix of the profile.
                for case in cases:
                    (root / "matched" / case / "reference.revision").unlink()
                last = root / "matched" / cases[-1] / "reference.wasm"
                correct = last.read_bytes()
                last.write_bytes(b"wrong")
                with self.assertRaisesRegex(SystemExit, "aquarius-sdk30"):
                    amm.build("aquarius")
                self.assertFalse(list(root.glob("matched/*/reference.revision")))
                last.write_bytes(correct)
                amm.build("aquarius")
                amm.build("aquarius")
                self.assertEqual(rebuild.call_count, 2)
                lock.write_text(lock.read_text() + "# changed dependency graph\n")
                with self.assertRaisesRegex(SystemExit, "Cargo.lock"):
                    amm.build("aquarius")
            self.assertEqual(rebuild.call_count, 2)

    def test_interrupted_suite_rebuild(self):
        with TemporaryDirectory() as tmp:
            root = Path(tmp)
            stamp = root / ".stamp"
            outputs = [root / "a.wasm", root / "b.wasm"]
            for path in outputs:
                path.write_bytes(path.name.encode())
            stamp.write_text(artifact_stamp("old\n", outputs))
            self.assertTrue(cache_matches(stamp, "old\n", outputs))
            self.assertFalse(cache_matches(stamp, "new\n", outputs))
            # An interrupted build replaced only one module. Even switching
            # back to the old pin must not reuse that mixed suite.
            outputs[1].write_bytes(outputs[0].read_bytes())
            self.assertFalse(cache_matches(stamp, "old\n", outputs))
            outputs[1].unlink()
            self.assertFalse(cache_matches(stamp, "old\n", outputs))

    def test_swapped_protocol_artifacts(self):
        with TemporaryDirectory() as tmp, patch.object(protocols, "REF", Path(tmp)), \
                patch.object(protocols, "ROOT", Path(tmp)), \
                patch.object(protocols, "REFLECTOR", {}) as original, \
                patch.object(protocols, "extract_archive") as extract, \
                patch.object(protocols.sdk30, "test_host"), \
                patch.object(protocols, "ensure_source", return_value=Path(tmp)), \
                patch.object(protocols, "tool_stamp", return_value="current\n"), \
                patch.object(protocols.subprocess, "run") as run:
            upstream = {}
            sdk = {}

            def compiled(_, tree):
                self.assertEqual(list(tree.iterdir()), [])
                target = tree / "target/wasm32v1-none/release"
                target.mkdir(parents=True)
                for name, data in upstream.items():
                    (target / name).write_bytes(data)

            def rebind(tree, _):
                target = tree / "target/wasm32v1-none/release"
                for name, data in sdk.items():
                    (target / name).write_bytes(data)
                return nullcontext()

            extract.side_effect = compiled
            protocols.sdk30.test_host.side_effect = rebind
            manifest = Path(tmp) / "conformance/reflector-sdk30.txt"
            manifest.parent.mkdir()
            pins = []
            outputs = []
            for case, _, artifact in protocols.inventory("reflector"):
                data = f"original {case}".encode()
                upstream[f"{artifact}.wasm"] = data
                original[case] = sha256(data).hexdigest()
                sdk[f"{artifact}.wasm"] = case.encode()
                pins.append(f"{case}\t{sha256(case.encode()).hexdigest()}\n")
                outputs.append(Path(tmp) / "matched" / case / "reference.wasm")
            manifest.write_text("".join(pins))
            protocols.build("reflector")
            self.assertEqual(extract.call_count, 2)
            self.assertFalse(any(call.args[1].exists() for call in extract.call_args_list))
            run.reset_mock()
            protocols.build("reflector")
            run.assert_not_called()
            a, b = outputs
            a.write_bytes(b.read_bytes())
            protocols.build("reflector")
            self.assertEqual(a.read_bytes(), b"reflector_pulse")
            self.assertNotEqual(a.read_bytes(), b.read_bytes())
            original_a = a.with_name("upstream.wasm")
            self.assertEqual(original_a.read_bytes(), b"original reflector_pulse")
            for path in (a, original_a):
                name = path.stem
                path.write_bytes(b.read_bytes())
                stamp = path.with_suffix(".revision")
                stamp.write_text(artifact_stamp(f"current\n{name}\nreflector_pulse\n", [path]))
                with self.assertRaisesRegex(SystemExit, rf"reflector: .*{name}\.wasm: digest"):
                    protocols.build("reflector")
                stamp.unlink()
                protocols.build("reflector")
