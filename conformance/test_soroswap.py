"""Checks for Soroswap release inventories and crate disambiguators."""
from contextlib import ExitStack
from hashlib import sha256
import json
from pathlib import Path
import shlex
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

import soroswap
import soroswap_rustc
from check_soroswap import CREATE, PAIR, PROFILES, TRADE_PAIR, check, compare, frozen_limits
from generate_soroswap_limits import generate, minima, render
from paired_artifacts import revision, sdk_hashes, soro_hashes
from paired_fixtures import linker, observation, observations
from paired_observations import POOL, VOID, addr, encoded, mock_instance, u32, vec


class SoroswapCosts(unittest.TestCase):
    def test_profile_targets_children_and_linkers_are_binding(self):
        # Synthetic observations at the independently pinned ceilings.
        directory = Path(__file__).parent
        upstream = {case: hashes for case, _, _, _, *hashes in
                (line.split("\t") for line in (directory / "soroswap-markers.txt").read_text().splitlines()
                 if not line.startswith("#"))}
        pins = sdk_hashes(directory, "soroswap")
        ceilings = frozen_limits((directory / "soroswap-limits.json").read_bytes())
        roots = {case: digest for case, digest in soro_hashes(directory).items() if case in pins}
        rows, trades = [], []
        for i, profile in enumerate(PROFILES):
            modules = {}
            for case, hashes in pins.items():
                modules[case] = dict(case=case, suite="amm", protocol=30, sdk_protocol=30,
                                     upstream=upstream[case][i],
                                     revision=revision("amm", case),
                                     soro=roots[case], sdk=hashes[i], full=[10, 12], core=[8, 9],
                                     companion=None)
            rows.append(dict(kind="inventory", host="30.0.1", profile=profile, filter="soroswap_",
                             local=None, modules=list(modules.values())))
            traces = {}
            for key, vector in ceilings.items():
                tag, case, *fields = shlex.split(key)
                costs = dict(soro=vector, sdk=vector)
                if tag == "LINKER_COST":
                    modules[case]["linker"] = linker(costs)
                    continue
                name, ordinal, method = fields
                child = dict(pair=roots[PAIR], prior=4095, instance=518400, code=518400) if key == CREATE else None
                seen = observations(tag == "CONSTRUCTOR")
                if case == "soroswap_factory" and method == "create_pair":
                    for side in ("soro", "sdk"):
                        if child:
                            obs = seen[side] = observation(outcome=addr(7))
                            obs["before"]["code"].append([roots[PAIR], 4095])
                            obs["after"]["code"].append([roots[PAIR], 518400])
                            obs["after"]["storage"].append(mock_instance(7, roots[PAIR], 518400))
                        else:
                            seen[side] = observation(success=False, outcome=u32(2) + u32(0) + u32(202))
                traces.setdefault((case, name), []).append(dict(
                    kind="call", case=case, scenario=name, ordinal=int(ordinal[1:]), method=method,
                    deployment=tag == "CONSTRUCTOR", implementations=[roots[case], pins[case][i]],
                    child=child, costs=costs, probe=None, disposition="EXACT", **seen))
            rows.extend(row for trace in traces.values() for row in trace)
            rows.append(dict(kind="summary", calls=176, constructors=18, approved=0, regressions=0))
            for rust in (False, True):
                trades.append(dict(version=1, profile=profile, rust=rust, count=2,
                                   pair=pins[PAIR][i] if rust else TRADE_PAIR))

        with TemporaryDirectory() as tmp:
            path, trade = Path(tmp) / "costs", Path(tmp) / "trades"

            def validate():
                path.write_text("".join(json.dumps(dict(version=3, sequence=j, **row)) + "\n"
                                        for j, row in enumerate(rows)))
                trade.write_text("".join(json.dumps(row) + "\n" for row in trades))
                return check(path, trade)

            # These are synthetic costs and placeholder host results. Check
            # that production rejects them before testing the profile checks.
            with self.assertRaisesRegex(ValueError, "changed SDK observations") as changed:
                validate()
            for case in pins:
                for profile in PROFILES:
                    self.assertRegex(str(changed.exception),
                                     rf"{case} \[{profile}\]: expected [0-9a-f]{{64}}, got [0-9a-f]{{64}}")
            self.enterContext(patch("paired.check_observations"))
            self.assertEqual(len(validate()["operations"]), 181)
            with patch("generate_soroswap_limits.verify_builds", return_value=pins):
                self.assertEqual(generate(path, None), (directory / "soroswap-limits.json").read_text())
                path.write_text("".join(path.read_text().splitlines(keepends=True)[:-1]))
                with self.assertRaisesRegex(ValueError, "missing or misordered record"):
                    generate(path, None)
            creation = next(row for row in rows if row.get("child"))
            for ledger in (1, 518401):
                with self.subTest(ledger=ledger), ExitStack() as changes:
                    for row in rows:
                        if row.get("child"):
                            for side in ("soro", "sdk"):
                                changes.enter_context(patch.dict(row[side]["inputs"], ledger=ledger))
                    with self.assertRaisesRegex(ValueError, "creation ledger"):
                        validate()
            for obj in (creation, rows[179], modules[PAIR]["linker"]):
                with patch.dict(obj["soro"]["inputs"], timestamp=1), patch.dict(obj["sdk"]["inputs"], timestamp=1):
                    with self.assertRaisesRegex(ValueError, "observations differ by inventory"):
                        validate()
            events = [encoded(vec(POOL, vec(), VOID))]
            with patch.dict(creation["soro"], events=events), patch.dict(creation["sdk"], events=events):
                with self.assertRaisesRegex(ValueError, "observations differ by inventory"):
                    validate()
            child = creation["child"]
            before, after = (creation["soro"][s] for s in ("before", "after"))
            pair = roots[PAIR]

            def replaced_child(code, ttl):
                return dict(after, storage=before["storage"] + [mock_instance(7, code, ttl)])

            for change, reason in [
                (dict(outcome=encoded(VOID), expected=encoded(VOID)), "pair address"),
                (dict(outcome=encoded(addr(8)), expected=encoded(addr(8))), "pair instance"),
                (dict(before=dict(before, storage=after["storage"])), "pre-existing pair"),
                (dict(after=dict(after, storage=before["storage"])), "pair instance"),
                (dict(before=dict(before, code=[[None, 4095], [pair, 4096]])), "pair code expiry"),
                (dict(after=dict(after, code=[[None, 4095], [pair, 518399]])), "pair code expiry"),
                (dict(after=replaced_child("f" * 64, 518400)), "pair instance"),
                (dict(after=replaced_child(pair, 518399)), "pair instance"),
            ]:
                with patch.dict(creation["soro"], change), patch.dict(creation["sdk"], change):
                    with self.subTest(reason=reason), self.assertRaisesRegex(ValueError, reason):
                        validate()
            creation["child"] = None
            with self.assertRaisesRegex(ValueError, "wrong call.*create_pair"):
                validate()
            creation["child"] = child
            for trade_row in trades[::2]:
                trade_row["pair"] = "c" * 64
            with self.assertRaisesRegex(ValueError, "router child inventory"):
                validate()
            for trade_row in trades[::2]:
                trade_row["pair"] = TRADE_PAIR
            # Change every profile, including calls and the factory child.
            for original in (roots[PAIR], pins[PAIR][1]):
                saved = rows
                old = mock_instance(7, original, 518400)[1]
                new = mock_instance(7, "f" * 64, 518400)[1]
                rows = json.loads(json.dumps(rows).replace(original, "f" * 64).replace(old, new))
                with self.assertRaisesRegex(ValueError, "wrong module hashes"):
                    validate()
                rows = saved
            for obj, key, bad in [(child, "prior", 4096), (child, "instance", 518399),
                                  (child, "pair", "e" * 64), (child, "code", 518401),
                                  (rows[178], "profile", "second"), (rows[1], "implementations", ["a"*64]*2),
                                  (modules[PAIR], "linker", None), (trades[1], "pair", pins[PAIR][1]),
                                  (modules[PAIR], "upstream", upstream[PAIR][0]),
                                  (trades[0], "rust", 0), (trades[5], "count", 1)]:
                original = obj[key]
                obj[key] = bad
                with self.subTest(key=key), self.assertRaises(ValueError):
                    validate()
                obj[key] = original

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
        self.assertEqual(limits[8], 123_815_663_010)
        drift = limits.copy()
        # Simulate a 127-byte increase in charged pair code size.
        drift[8] += 127 * (518_400 - 4095)
        with self.assertRaisesRegex(ValueError, "metric 8"):
            compare(CREATE, [(drift, drift)] * 3, limits)

    def test_generator_uses_only_sdk_columns_and_requires_all_profiles(self):
        profiles = {p: {CREATE: ([1] * 16, [10 + (i + j) % 3 for i in range(16)])}
                    for j, p in enumerate(PROFILES)}
        self.assertEqual(minima(profiles), {CREATE: [10] * 16})
        profiles["second"][CREATE][1].pop()
        with self.assertRaisesRegex(ValueError, "invalid costs"):
            minima(profiles)
        del profiles["second"][CREATE]
        with self.assertRaisesRegex(ValueError, "operation mismatch"):
            minima(profiles)
        del profiles["second"]
        with self.assertRaisesRegex(ValueError, "wrong Soroswap profiles"):
            minima(profiles)

    def test_generator_preserves_original_linker_probes(self):
        limits = frozen_limits(Path(__file__).with_name("soroswap-limits.json").read_bytes())
        key = next(k for k in limits if k.startswith("LINKER_COST "))
        limits[key][0] += 1
        with self.assertRaisesRegex(ValueError, "original linker ceilings"):
            render(limits)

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
            with patch.object(soroswap, "REFERENCE", root), \
                    patch.object(soroswap, "cache_matches", return_value=True), \
                    patch.object(soroswap.subprocess, "run") as validate:
                for profile in ("legacy", "first"):
                    for case, _, _ in rows:
                        wasm = soroswap.output(case, profile)
                        wasm.parent.mkdir(parents=True, exist_ok=True)
                        wasm.write_bytes(f"{case}:{profile}".encode())
                wrong = soroswap.output("soroswap_pair", "first")
                wrong.write_bytes(b"soroswap_pair:legacy")
                with self.assertRaisesRegex(SystemExit, "first.wasm: digest"):
                    soroswap.build_profiles(rows, pins, "test", True)
                self.assertTrue(validate.called)
                self.assertNotIn(wrong, [call.args[0][-1] for call in validate.call_args_list])

    def test_wrapper_only_changes_named_local_crate_identity(self):
        args = ["rustc", "--crate-name", "soroswap_pair", "-C", "opt-level=z",
                "-C", "metadata=path", "--target", "wasm32v1-none"]
        for profile in soroswap.PROFILES:
            actual = soroswap_rustc.command(args.copy(), profile)
            self.assertNotEqual(actual[6], args[6])
            self.assertEqual(actual[:6] + actual[7:], args[:6] + args[7:])
        args[2] = "soroban_sdk"
        self.assertEqual(soroswap_rustc.command(args.copy(), "first"), args)
