"""Negative controls for versioned paired-meter evidence, without upstream artifacts."""
from copy import deepcopy
from dataclasses import asdict
from hashlib import sha256
import json
from pathlib import Path
import re
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

import oz_checkpoints
from paired import (APPROVALS, DEPOSIT, GOVERNOR, LIQUIDITY, NATIVE, ROOT, STELLAR, SUPPLEMENTAL, VOTES, call_inventory,
                    expected_calls, expected_inventory, observation_group, observation_pins, read_runs)
from paired_artifacts import REFLECTOR, marker_hashes, revision, sdk_hashes, soro_hashes
from paired_fixtures import costs, linker as probe, observation, observations
from paired_observations import (DIAGNOSTIC_COSTS, EXHAUSTED, POOL, PROBE_CODE, REVIEWED_COSTS, ROOT as MERKLE_ROOT,
                                 SECOND_DEPOSIT_NONCE, STOCK, TRACES, UPGRADES, VOID, addr, call_auth, check_decision,
                                 delegate_instances, deployment_auth, deposit_effects, encoded, instance_key,
                                 liquidity_effects, mock_instance, opaque, recording_nonce, sc_i128, sc_u32, score,
                                 u32, vec, xdr)


# One ledger of rent on a 104-byte entry, no write.
TTL_BUMP = [100000, 150000, 0, 2, 0, 0, 0, 0, 104, 1, 0, 0, 2614, 2544, 0, 212]


class CallInventory(unittest.TestCase):
    def test_governor_retries_cannot_be_dropped_from_the_call_inventory(self):
        modules, traces = expected_inventory(("protocol",), "governor_", ROOT)
        self.assertEqual(len(modules), 5)
        self.assertEqual(set(traces), GOVERNOR.keys())
        self.assertEqual(sum(len(list(expected_calls(t))) for t in traces), 70)
        trace = "governor_admin", "clawback removes delegated voting power"
        changed = call_inventory()[trace].copy()
        changed.remove("clawback")
        with patch("paired.call_inventory", return_value={trace: changed}), \
                self.assertRaisesRegex(ValueError, "differs from required trace"):
            list(expected_calls(trace))

    def test_strict_inventory_matches_source_scenarios(self):
        _, traces = expected_inventory((*NATIVE, "amm", "protocol"), "", ROOT)
        pinned = {(case, name) for case, name in call_inventory()
                   if case != "pagebook" and not name.startswith("local::")}
        self.assertEqual(set(traces), pinned)
        checkpoints = []
        for name, _, methods in oz_checkpoints.scenarios():
            trace = oz_checkpoints.CASE, "local::governor_checkpoints_" + name
            self.assertEqual(methods, [op for _, op, _, _ in expected_calls(trace)])
            checkpoints.append(trace)
        self.assertEqual(len(checkpoints), 12)
        local = [trace for trace in call_inventory() if trace[1].startswith("local::")]
        self.assertCountEqual([*SUPPLEMENTAL.values(), *checkpoints], local)
        self.assertEqual({observation_group(*trace) for trace in call_inventory()}, observation_pins().keys())

    def test_matching_hosts_must_reproduce_the_reviewed_scenario(self):
        case = "governor_admin"
        scenario = "clawback removes delegated voting power"
        directory = ROOT / "conformance"
        soro = soro_hashes(directory)[case]
        sdk, = sdk_hashes(directory, "governor")[case]
        upstream, = marker_hashes(directory, "governor")[case]
        module = dict(suite="protocol", case=case, revision=revision("protocol", case),
                      protocol=30, sdk_protocol=30, upstream=upstream, soro=soro, sdk=sdk,
                      full=[10, 20], core=[8, 9], linker=probe(costs()), companion=None)
        rows = [dict(kind="inventory", host="30.0.1", profile="reference", filter=case, local=None, modules=[module])]
        for i, method, deploy, _ in expected_calls((case, scenario)):
            rows.append(dict(kind="call", case=case, scenario=scenario, ordinal=i, method=method,
                             deployment=deploy, implementations=[soro, sdk], costs=costs(deploy), probe=None,
                             child=None, disposition="EXACT", **observations(deploy)))
        rows.append(dict(kind="summary", calls=8, constructors=1, approved=0, regressions=0))
        path = Path(self.enterContext(TemporaryDirectory())) / "governor.jsonl"

        def read():
            path.write_text("".join(json.dumps(dict(version=3, sequence=i, **row)) + "\n"
                                    for i, row in enumerate(rows)))
            return read_runs(path, ("protocol",), case)

        # Genuine module hashes and methods, but every call takes no arguments and returns void.
        with self.assertRaisesRegex(ValueError, "changed SDK observations: governor_admin"):
            read()
        # A small independently pinned fixture with a rejection, retry and signer.
        failed = observation(args=vec(addr(1), sc_i128(101)), outcome=u32(2) + u32(0) + u32(10), success=False)
        args = vec(addr(1), sc_i128(10))
        retry = observation(args=args)
        retry["auth"] = call_auth(2, b"clawback", args)
        rows[6].update(soro=failed, sdk=failed)
        rows[7].update(soro=retry, sdk=retry)
        pin = "f4727565afc53307ec8147373e629eb8694b4a606c47e3be051d5612d5fee920"
        state = failed["before"] | dict(code=[[None, 4094]])
        mock = encoded(vec(addr(2), opaque(15, b"balance"), vec(addr(1)), sc_i128(100)))
        with patch.dict(observation_pins(), {case: pin}):
            read()
            linker = module["linker"]
            with patch.dict(linker["soro"]["inputs"], timestamp=1), \
                    patch.dict(linker["sdk"]["inputs"], timestamp=1), \
                    self.assertRaisesRegex(ValueError, "changed SDK observations"):
                read()
            for obj, change in [(retry, dict(auth=[])), (retry["inputs"], dict(ledger=1)),
                                (retry["inputs"], dict(mocks=[mock])), (retry["inputs"], dict(timestamp=9)),
                                (retry["inputs"], dict(ttl_limits=[4096, 16, 6_311_999])),
                                (retry["inputs"], dict(args=encoded(vec(addr(1), sc_i128(9))))),
                                (rows[6], dict(soro=retry, sdk=retry)),
                                (failed, dict(before=state, after=state))]:
                with self.subTest(change=change), patch.dict(obj, change), \
                        self.assertRaisesRegex(ValueError, "changed SDK observations"):
                    read()


class PairedEvidence(unittest.TestCase):
    def setUp(self):
        directory = TemporaryDirectory()
        self.addCleanup(directory.cleanup)
        self.root = Path(directory.name)
        self.path = self.root / "meter.jsonl"
        (self.root / "examples").mkdir()
        (self.root / "conformance").mkdir()
        (self.root / "conformance/oz-tests.txt").write_text("")
        artifacts = {case: {"sha256": [["a" * 64], "b" * 64]} for case in
                     ("alloc", "counter", *STELLAR.values(), "examples/upgradeable/v2", "examples/fungible-votes")}
        artifacts[DEPOSIT[0]] = {"sha256": [["a" * 64], APPROVALS[DEPOSIT]]}
        artifacts["upgradeable_contract/new_contract"] = {"sha256": [["c" * 64], "d" * 64]}
        artifacts["examples/upgradeable/lazy-v1"] = {"sha256": [["a" * 64], "b" * 64]}
        artifacts["examples/upgradeable/lazy-v2"] = {"sha256": [["c" * 64], "d" * 64]}
        artifacts["examples/upgradeable/v1"] = {"sha256": [["c" * 64], "d" * 64]}
        (self.root / "conformance/status.json").write_text(json.dumps({"artifacts": artifacts}))
        (self.root / "conformance/paired-soro.txt").write_text(
            VOTES + "\t" + "c" * 64 + "\n")
        (self.root / "conformance/votes.sha256").write_text("d" * 64)
        directory = self.root / "conformance"
        native = {k: v["sha256"][1] for k,v in artifacts.items() if k.startswith("examples/")}
        (directory / "oz-upstream.txt").write_text("".join(
            f"{case}\t{'e' * 64}\n" for case in native))
        (directory / "stellar-upstream.txt").write_text(f"{DEPOSIT[0]}\t{'e' * 64}\n")
        (directory / "oz-sdk30.txt").write_text("".join(
            f"{case}\t{digest}\n" for case, digest in (native | {VOTES: "d" * 64}).items()))
        (directory / "stellar-sdk30.txt").write_text(f"{DEPOSIT[0]}\t{APPROVALS[DEPOSIT]}\n")
        self.case = "alloc"
        self.suite(self.case, "alloc::test::space # · and punctuation")
        self.enterContext(patch.dict(call_inventory(), {
            ("alloc", "alloc::test::space # · and punctuation"): ["@", "sum", "sum"],
            ("alloc", "alloc::second"): ["@", "sum"],
            ("counter", "counter::one"): ["@", "sum"],
        }))
        self.module = dict(suite="stellar", case=self.case, protocol=30, sdk_protocol=30, upstream="b"*64,
                           revision=revision("stellar", self.case),
                           soro="a" * 64, sdk="b" * 64, full=None, core=None, companion=None, linker=None)
        self.rows = [
            dict(kind="inventory", host="30.0.1", profile="reference", filter=self.case,
                 local=None, modules=[self.module]),
            self.call(0, "__constructor"), self.call(1, "sum"), self.call(2, "sum"),
            dict(kind="summary", calls=3, constructors=1, approved=0, regressions=0),
        ]

    def suite(self, case, *names, suite="stellar"):
        (self.root / f"conformance/{suite}-tests.txt").write_text(f"{case}\tfixture.soro\t{len(names)}\n")
        (self.root / "examples/fixture.soro").write_text("contract Fixture {}\n")
        (self.root / "examples/fixture.test.soro").write_text(
            "".join(f'test "{name}" {{ assert true }}\n' for name in names))

    def oz_suite(self, scenario):
        (self.root / "conformance/stellar-tests.txt").write_text("")
        self.suite(self.case, scenario, suite="oz")
        self.module.update(suite="oz", revision=revision("oz", self.case), upstream="e"*64)

    def call(self, index, method):
        deployment = method == "__constructor"
        return dict(kind="call", case=self.case, scenario="alloc::test::space # · and punctuation",
                    ordinal=index, method=method, deployment=deployment,
                    implementations=[self.module["soro"], self.module["sdk"]],
                    costs=costs(deployment), probe=None, child=None, disposition="EXACT",
                    **observations(deployment))

    def lines(self):
        return [json.dumps(dict(version=3, sequence=i, **row)) + "\n"
                for i, row in enumerate(self.rows)]

    def read(self, lines=None, suites=NATIVE):
        self.path.write_text("".join(self.lines() if lines is None else lines))
        # These unit fixtures exercise individual checks on fragments of scenarios.
        # CallInventory exercises the full workload check with production pins.
        with patch("paired.check_observations"):
            run, = read_runs(self.path, suites, self.case, local=self.rows[0]["local"], root=self.root)
        return run

    def reject_substitutions(self, module, suites=NATIVE, keys=("soro", "sdk")):
        self.read(suites=suites)
        for key in keys:
            lines = [line.replace(module[key], "f" * 64) for line in self.lines()]
            # Keep upgrade inputs consistent with the substitution so the
            # independent artifact pin is what rejects the changed module.
            for i, row in enumerate(self.rows[1:-1], 1):
                if row["method"] == "upgrade":
                    args = row[key]["inputs"]["args"]
                    changed = xdr(args).replace(bytes.fromhex(module[key]), b"\xff" * 32)
                    lines[i] = lines[i].replace(args, encoded(changed))
                    if key == "soro":
                        for _, invocation in row[key]["auth"]:
                            changed = xdr(invocation).replace(bytes.fromhex(module[key]), b"\xff" * 32)
                            lines[i] = lines[i].replace(invocation, encoded(changed))
            with self.subTest(case=module["case"], side=key), self.assertRaisesRegex(ValueError, "wrong .*hash"):
                self.read(lines, suites)

    def reject_matching_inventory(self, scenario, suites=NATIVE):
        """Make the inventory agree with a damaged journal; independent checks must still fail."""
        ops = ["@" if row["deployment"] else row["method"]
               for row in self.rows[1:-1] if row["scenario"] == scenario]
        with patch.dict(call_inventory(), {(self.case, scenario): ops}):
            with self.assertRaisesRegex(ValueError, "differs from required trace"):
                self.read(suites=suites)

    def test_strict_and_supplemental_bind_both_native_hashes(self):
        self.reject_substitutions(self.module)
        local = "local::allocation_boundaries"
        self.enterContext(patch.dict(call_inventory(), {(self.case, local): ["@", "sum"]}))
        self.suite(self.case, self.rows[1]["scenario"], local)
        self.rows[0]["local"] = local
        self.rows[-1:-1] = [dict(row, scenario=local) for row in self.rows[1:3]]
        self.rows[-1].update(calls=5, constructors=2)
        self.reject_substitutions(self.module)
        (self.root / "conformance/status.json").write_text('{"artifacts":{}}')
        with self.assertRaisesRegex(ValueError, "wrong native module"):
            self.read()

    def test_votes_facade_has_its_own_pins(self):
        self.case = self.rows[0]["filter"] = self.module["case"] = "examples/fungible-votes"
        scenario = self.case + "::package_votes::checkpoint"
        self.enterContext(patch.dict(call_inventory(), {(VOTES, scenario): ["@", "sum", "sum"]}))
        self.oz_suite(scenario)
        self.module["companion"] = dict(case=VOTES, protocol=30, sdk_protocol=30, upstream="d"*64, soro="c" * 64, sdk="d" * 64)
        for row in self.rows[1:-1]:
            row.update(case=VOTES, scenario=scenario, implementations=["c" * 64, "d" * 64])
        self.reject_substitutions(self.module["companion"])
        with patch.dict(self.module["companion"], sdk_protocol=28), self.assertRaisesRegex(ValueError, "protocol"):
            self.read()

    def test_amm_and_protocol_artifacts(self):
        directory = self.root / "conformance"
        for name in ("paired-soro.txt", "aquarius-markers.txt", "sdk20-markers.txt"):
            (directory / name).write_bytes((ROOT / "conformance" / name).read_bytes())
        soro = soro_hashes(directory)
        for case, suite in (("aquarius_plane", "amm"), ("governor_admin", "protocol"),
                            ("reflector_beam", "protocol"), ("pagebook", "protocol")):
            self.case = self.rows[0]["filter"] = case
            self.enterContext(patch.dict(call_inventory(), {(case, self.rows[1]["scenario"]): ["@", "sum", "sum"]}))
            self.suite(case, self.rows[1]["scenario"], suite=suite)
            linker = None
            if case == "pagebook":
                wasm = self.root / "target/reference/matched/pagebook/reference.wasm"
                wasm.parent.mkdir(parents=True)
                wasm.write_bytes(b"local SDK")
                wasm.with_name("upstream.wasm").write_bytes(b"original")
                upstream = sha256(b"original").hexdigest()
                protocol, left, sdk = 27, "a" * 64, sha256(wasm.read_bytes()).hexdigest()
            else:
                left = soro[case]
                protocol = {"aquarius_plane": 22, "governor_admin": 20, "reflector_beam": 28}[case]
                if case in REFLECTOR:
                    sdk = REFLECTOR[case]
                else:
                    sdk, = marker_hashes(directory, case.partition("_")[0])[case]
                    linker = probe(costs())
                upstream, sdk = sdk, "b"*64
                (directory / f"{case.partition('_')[0]}-sdk30.txt").write_text(f"{case}\t{sdk}\n")
            self.module.update(case=case, suite=suite, protocol=30, sdk_protocol=30, upstream=upstream, soro=left,
                               revision=revision(suite, case),
                               sdk=sdk, full=[10, 20], core=[8, 9], linker=linker)
            for row in self.rows[1:-1]:
                row.update(case=case, implementations=[left, sdk])
            for change in (dict(protocol=protocol), dict(sdk_protocol=protocol)):
                with patch.dict(self.module, change), self.assertRaisesRegex(ValueError, "protocol mismatch"):
                    self.read(suites=(suite,))
            self.reject_substitutions(self.module, (suite,), ("sdk", "upstream") if case == "pagebook" else ("soro", "sdk", "upstream"))

    def test_missing_module_or_scenario_even_after_recounting(self):
        # Select both alloc and counter, independently of whole-suite totals.
        self.case = self.rows[0]["filter"] = "o"
        self.suite("alloc", self.rows[1]["scenario"], "alloc::second")
        with self.assertRaisesRegex(ValueError, "scenario inventory"):
            self.read()
        self.rows.insert(-1, dict(self.rows[1], scenario="alloc::second"))
        self.rows[-1].update(calls=4, constructors=2)
        with self.assertRaisesRegex(ValueError, "sum.*got None"):
            self.read()
        self.rows.insert(-1, dict(self.rows[2], scenario="alloc::second"))
        self.rows[-1]["calls"] = 5
        self.read()
        self.rows[0]["modules"].append(dict(self.module, case="counter"))
        with (self.root / "conformance/stellar-tests.txt").open("a") as f:
            f.write("counter\tcounter.soro\t1\n")
        (self.root / "examples/counter.soro").write_text("contract Counter {}\n")
        (self.root / "examples/counter.test.soro").write_text('test "counter::one" { assert true }\n')
        with self.assertRaisesRegex(ValueError, "scenario inventory"):
            self.read()
        for row in self.rows[1:3]:
            self.rows.insert(-1, dict(row, case="counter", scenario="counter::one"))
        self.rows[-1].update(calls=7, constructors=3)
        self.read()
        del self.rows[4:6]
        self.rows[-1].update(calls=5, constructors=2)
        with self.assertRaisesRegex(ValueError, "scenario inventory"):
            self.read()

    def test_native_totals_and_all_entry_points(self):
        self.read()
        with patch.dict(self.rows[1], disposition="CPU_ONLY"), self.assertRaisesRegex(ValueError, "disposition"):
            self.read()
        with patch.dict(self.rows[0], strict=False), self.assertRaisesRegex(ValueError, "invalid Inventory"):
            self.read()
        bad = self.rows[1]["costs"]["sdk"].copy()
        bad[12] += 1
        with patch.dict(self.rows[1]["costs"], sdk=bad):
            with self.assertRaisesRegex(ValueError, "wrong fees"):
                self.read()
        self.case = self.rows[0]["filter"] = ""
        with self.assertRaisesRegex(ValueError, "incomplete Stellar scenario inventory"):
            self.read()
        modules, traces = expected_inventory(NATIVE, "", ROOT)
        self.assertEqual({case for _, case in modules} | {VOTES}, {case for case, _ in traces})
        snapshot = json.loads((ROOT / "conformance/status.json").read_text())
        methods = [f"{case} · {op}" for case, name in traces
                   for _, op, deployment, _ in expected_calls((case, name)) if not deployment]
        deployments = sum(call_inventory()[trace].count("@") for trace in traces)
        self.assertEqual((len(modules), len(traces), deployments, len(methods), len(set(methods))),
                         (89, 573, 674, 3859, 415))
        self.assertEqual(len(methods), snapshot["nativeCount"])
        self.assertEqual(set(methods), set(snapshot["nativeCpu"]))

    def test_supplemental_requires_each_sum_in_its_own_scenario(self):
        imported = "alloc::test::test"
        for local, count in [("local::allocation_boundaries", 6), ("local::capacity_growth", 16)]:
            self.suite(self.case, imported, local)
            self.rows[0]["local"] = local
            for first, second in [(3, count), (1, 1), (2, count + 1)]:
                self.rows[1:-1] = [
                    dict(self.call(i, "sum" if i else "__constructor"), scenario=name)
                    for name, n in [(imported, first), (local, second)] for i in range(n + 1)
                ]
                self.rows[-1].update(calls=first + second + 2, constructors=2)
                if first == 3:
                    self.read()
                    self.rows[-2]["method"] = "other"
                    with self.assertRaisesRegex(ValueError, local + ".*sum.*other"):
                        self.read()
                else:
                    with self.assertRaisesRegex(ValueError, imported + ".*sum"):
                        self.read()

    def test_unpinned_scenario_fails_even_when_declared(self):
        del call_inventory()[self.case, self.rows[1]["scenario"]]
        with self.assertRaisesRegex(ValueError, "missing call inventory"):
            self.read()

    def test_resets_require_the_exact_method_and_deployment_sequence(self):
        scenario = "alloc::test::space # · and punctuation"
        call_inventory()[self.case, scenario] = ["@", "sum", "@", "read"]
        self.rows[1:-1] = [
            self.call(i, op)
            for i, op in enumerate(["__constructor", "sum", "__constructor", "read"])
        ]
        self.rows[-1].update(calls=4, constructors=2)
        self.read()
        with patch.dict(self.rows[4], method="bogus"), self.assertRaisesRegex(ValueError, "read.*bogus"):
            self.read()
        with (patch.dict(self.rows[2], method="read"), patch.dict(self.rows[4], method="sum"),
              self.assertRaisesRegex(ValueError, "sum.*read")):
            self.read()
        with patch.dict(self.rows[4], ordinal=2), self.assertRaisesRegex(ValueError, "wrong ordinal"):
            self.read()
        self.rows[3]["deployment"] = False  # Direct call to the reserved symbol.
        self.rows[-1]["constructors"] = 1
        with self.assertRaisesRegex(ValueError, "wrong call"):
            self.read()

    def test_native_calls_and_inventory_bind_both_hashes(self):
        self.read()
        with patch.dict(self.module, sdk_protocol=28), self.assertRaisesRegex(ValueError, "protocol mismatch"):
            self.read()
        for index, key in enumerate(("soro", "sdk")):
            original = self.module[key]
            self.rows[1]["implementations"][index] = "c" * 64
            with self.assertRaisesRegex(ValueError, "wrong implementation"):
                self.read()
            self.module[key] = "c" * 64
            for row in self.rows[1:-1]:
                row["implementations"][index] = self.module[key]
            with self.assertRaisesRegex(ValueError, "wrong native module"):
                self.read()
            self.module[key] = original
            for row in self.rows[1:-1]:
                row["implementations"][index] = original

    def upgrade_calls(self, scenario, methods, old, new):
        switch = methods.index("upgrade") + 1
        self.rows[1:-1] = [dict(self.call(i, op), scenario=scenario, implementations=old if i < switch else new)
                           for i, op in enumerate(methods)]
        for i, row in enumerate(self.rows[1:-1]):
            step = UPGRADES[scenario][i]
            self.assertEqual(step.method, row["method"])
            for side, code in zip(("soro", "sdk"), new, strict=True):
                obs = row[side] = observation(args=step.arguments(code), outcome=step.result, deployment=row["deployment"],
                                              success=not step.result.startswith(u32(2)))
                obs["auth"] = step.authorization(step.arguments(new[0]))
                if step.event:
                    obs["events"] = [encoded(step.event)]
                    costs = row["costs"][side]
                    costs[7] = len(step.event) - 12
                    costs[12] += (costs[7] * 5000 + 1023) // 1024
                if i >= switch - 1:
                    if i == switch - 1:
                        obs["upgrade"] = new[0]
                        # Replacing the executable rewrites the empty 104-byte instance.
                        costs = row["costs"][side]
                        costs[4], costs[6] = 1, 104
                        costs[12] += 4152
                    for state in (obs["before"], obs["after"]):
                        state["code"].append([new[0], 4095])
        install = self.rows[switch]
        install["control"] = dict(method="upgrade", implementation=old[1], observation=deepcopy(install["soro"]),
                                  costs=install["costs"]["sdk"].copy(), recording_nonce=None)
        self.rows[-1]["calls"] = len(methods)

    def reject_both(self, row, message, **change):
        with self.subTest(ordinal=row["ordinal"], method=row["method"]):
            with patch.dict(row["soro"], change), patch.dict(row["sdk"], change):
                with self.assertRaisesRegex(ValueError, message):
                    self.read()

    def check_fixed_upgrade(self):
        install = next(r for r in self.rows[1:-1] if r["control"])
        fixed = install["control"]
        for index in (4, 6):
            invalid = install["costs"]["soro"].copy()
            invalid[index] -= 1
            with patch.dict(install["costs"], soro=invalid, sdk=invalid):
                with self.assertRaisesRegex(ValueError, "unmetered storage writes"):
                    self.read()
        for obj, change in [
            (install, dict(control=None)), (self.rows[1], dict(control=fixed)),
            (fixed, dict(implementation=install["implementations"][0])),
            (fixed, dict(method="version")), (fixed, dict(recording_nonce=SECOND_DEPOSIT_NONCE)),
            (fixed["observation"], dict(inputs=install["sdk"]["inputs"])),
            (fixed["observation"], dict(auth=[])),
        ]:
            with patch.dict(obj, change), self.assertRaisesRegex(ValueError, "control coverage|fixed upgrade"):
                self.read()
        fixed_costs = fixed["costs"].copy()
        fixed_costs[1] = install["costs"]["soro"][1] - 1
        with patch.dict(fixed, costs=fixed_costs), self.assertRaisesRegex(ValueError, "fixed target.*exceeds"):
            self.read()

    def test_companion_starts_v2_and_switches_only_after_upgrade(self):
        self.case = "examples/upgradeable/v2"
        scenario = self.case + "::test::test_mint_between_upgrade_and_migrate"
        self.oz_suite(scenario)
        self.module["case"] = self.rows[0]["filter"] = self.case
        self.module["companion"] = dict(case="examples/upgradeable/v1", protocol=30, sdk_protocol=30, upstream="e"*64,
                                        soro="c" * 64, sdk="d" * 64)
        methods = ["__constructor", "grant_role", "grant_role", "grant_role", "upgrade",
                   "mint", "total_supply", "migrate", "total_supply"]
        v1, v2 = ["c" * 64, "d" * 64], ["a" * 64, "b" * 64]
        self.upgrade_calls(scenario, methods, v1, v2)
        for field, value, message in [("upgrade", None, "upgrade destination"),
                                      ("expected", "test", "unexpected result")]:
            self.reject_both(self.rows[5], message, **{field: value})
        self.reject_substitutions(self.module)
        self.reject_substitutions(self.module["companion"])
        with patch.dict(self.rows[5]["sdk"]["inputs"], args=encoded(vec(opaque(13, bytes.fromhex(v2[1])), addr(2)))):
            with self.assertRaisesRegex(ValueError, "different upgrade arguments"):
                self.read()
        for i, row in enumerate(self.rows[1:-1]):
            row["implementations"] = v2 if i < 5 else v1
            with self.subTest(ordinal=i), self.assertRaisesRegex(ValueError, "wrong implementation"):
                self.read()
            row["implementations"] = v1 if i < 5 else v2
        self.rows[5]["method"] = "grant_role"
        with self.assertRaisesRegex(ValueError, "upgrade.*grant_role"):
            self.read()

    def test_oz_upgrade_requires_migration_reads_authority_and_rejection(self):
        for version, test, companion in [
            ("lazy-v1", "test_lazy_migration", "lazy-v2"),
            ("v2", "test_mint_between_upgrade_and_migrate", "v1"),
            ("v2", "test_upgrade_and_migrate", "v1"),
        ]:
            with self.subTest(test=test):
                self.case = self.rows[0]["filter"] = self.module["case"] = "examples/upgradeable/" + version
                scenario = self.case + "::test::" + test
                self.oz_suite(scenario)
                self.module["companion"] = dict(case="examples/upgradeable/" + companion,
                                                protocol=30, sdk_protocol=30, upstream="e"*64,
                                                soro="c" * 64, sdk="d" * 64)
                old, new = ["a" * 64, "b" * 64], ["c" * 64, "d" * 64]
                if version == "v2":
                    old, new = new, old
                methods = [op for _, op, _, _ in expected_calls((self.case, scenario))]
                self.upgrade_calls(scenario, methods, old, new)
                if test == "test_upgrade_and_migrate":
                    burn_error = encoded(u32(2) + u32(0) + u32(104))
                    self.reject_both(self.rows[-2], "wrong migration result", expected=burn_error, outcome=burn_error)
                self.read()
                self.check_fixed_upgrade()
                for row in self.rows[1:-1]:
                    obs = row["soro"]
                    if row["method"] in ("__constructor", "set_score", "grant_role", "mint", "burn"):
                        wrong = dict(obs["inputs"], args=encoded(vec()))
                        auth = deployment_auth(vec()) if row["deployment"] else obs["auth"]
                        self.reject_both(row, "wrong upgrade arguments", inputs=wrong, auth=auth)
                        if row["method"] == "set_score" or not obs["success"]:
                            auth = call_auth(1, row["method"].encode(), xdr(obs["inputs"]["args"]))
                            self.reject_both(row, "authorization", auth=auth)
                        else:
                            self.reject_both(row, "authorization", auth=[])
                            if version == "v2" or row["method"] == "grant_role":
                                self.reject_both(row, "upgrade events", events=[])
                    if row["method"] in ("get_score", "total_supply", "balance"):
                        wrong = sc_i128(301)
                        if row["method"] == "get_score":
                            wrong = sc_u32(301) if row["ordinal"] == 3 else score(301)
                        self.reject_both(row, "wrong migration result", expected=encoded(wrong), outcome=encoded(wrong))
                    if row["method"] == "migrate":
                        wrong = dict(obs["inputs"], args=encoded(vec(addr(3))))
                        self.reject_both(row, "wrong upgrade arguments", inputs=wrong)
                        auth = [] if obs["success"] else call_auth(4, b"migrate", vec(addr(4)))
                        self.reject_both(row, "authorization", auth=auth)
                self.rows.pop(-2)
                self.rows[-1]["calls"] -= 1
                self.reject_matching_inventory(scenario)

    def test_stellar_upgrade_requires_both_versions_rejection_and_recovery(self):
        self.case = self.rows[0]["filter"] = self.module["case"] = STELLAR["stellar-upgrade"]
        scenario = self.case + "::test::test"
        self.suite(self.case, scenario)
        self.module["companion"] = dict(case="upgradeable_contract/new_contract", protocol=30, sdk_protocol=30, upstream="d"*64,
                                        soro="c" * 64, sdk="d" * 64)
        old, new = ["a" * 64, "b" * 64], ["c" * 64, "d" * 64]
        methods = ["__constructor", "version", "upgrade", "version", "new_v2_fn",
                   "upgrade", "handle_upgrade", "upgrade"]
        self.upgrade_calls(scenario, methods, old, new)
        self.check_fixed_upgrade()
        self.reject_both(self.rows[1], "authorization", auth=[])
        empty = dict(self.rows[1]["soro"]["inputs"], args=encoded(vec()))
        self.reject_both(self.rows[1], "upgrade arguments", inputs=empty, auth=deployment_auth(vec()))
        for i, change in [(4, dict(outcome=encoded(VOID), expected=encoded(VOID))),
                          (6, dict(outcome=encoded(VOID), expected=encoded(VOID), success=True, rollback=False)),
                          (8, dict(auth=[]))]:
            self.reject_both(self.rows[i], "wrong (version|migration|upgrade)", **change)
        self.reject_substitutions(self.module)
        self.reject_substitutions(self.module["companion"])
        with patch.dict(self.module["companion"], protocol=28), self.assertRaisesRegex(ValueError, "protocol"):
            self.read()
        original = deepcopy(self.rows)
        for i in range(2, len(methods)):
            with self.subTest(ordinal=i):
                self.rows = deepcopy(original)
                if methods[i] == "upgrade":
                    inputs = self.rows[i + 1]["sdk"]["inputs"]
                    with patch.dict(inputs, args=self.rows[i + 1]["soro"]["inputs"]["args"]):
                        with self.assertRaisesRegex(ValueError, "wrong upgrade hash argument"):
                            self.read()
                self.rows[i + 1]["implementations"] = new if i == 2 else old
                with self.assertRaisesRegex(ValueError, "wrong implementation"):
                    self.read()
                self.rows.pop(i + 1)
                for j, row in enumerate(self.rows[1:-1]):
                    row["ordinal"] = j
                self.rows[-1]["calls"] -= 1
                with self.assertRaisesRegex(ValueError, "wrong call"):
                    self.read()
                self.reject_matching_inventory(scenario)
        self.rows = original
        self.rows[6]["costs"]["soro"][15] = 3
        with self.assertRaisesRegex(ValueError, "upgrade.*exceeds"):
            self.read()

    def test_framing_and_order(self):
        self.assertEqual(self.read().calls[1].scenario, self.rows[2]["scenario"])
        a, b, c, d, e = self.lines()
        for lines in ([], [a, b, c, d], [a, b, d, c, e], [a, b, c, c, d, e],
                      [a, b, c, d, e, e], [a, b, c, d, e.rstrip()],
                      [a.replace('"version": 3', '"version": 2'), b, c, d, e],
                      [a, b, c.replace('"ordinal": 1', '"ordinal": 1, "ordinal": 1'), d, e]):
            with self.subTest(lines=lines), self.assertRaises(ValueError):
                self.read(lines)

    def test_exact_schema_identity_and_inventory(self):
        original = deepcopy(self.rows)
        for i, change in [
            (0, dict(profile="first")), (0, dict(strict=1)), (0, dict(modules=[])),
            (0, dict(modules=[self.module, self.module])), (0, dict(modules=[dict(self.module, protocol=28)])),
            (1, dict(deployment=1)), (2, dict(ordinal=2)), (2, dict(method="")),
            (2, dict(costs=dict(soro=[1] * 15, sdk=[2] * 15))), (2, dict(unexpected=True)),
            (2, dict(implementations=["a" * 64, "c" * 64])), (2, dict(disposition="APPROVED_DIFFERENCE")),
            (-1, dict(calls=4)), (-1, dict(approved=1)), (-1, dict(regressions=1)),
        ]:
            self.rows = deepcopy(original)
            self.rows[i].update(change)
            with self.subTest(change=change), self.assertRaises(ValueError):
                self.read()
        del self.rows[1]["probe"]
        self.rows[-1]["regressions"] = 0
        with self.assertRaises(ValueError):
            self.read()

    def test_each_field_and_each_repeated_invocation(self):
        for index in (1, 2, 3):
            values = self.rows[index]["costs"]["soro"]
            for counter in range(16):
                original = values[counter]
                for bad in (True, -1, 1.0, 2**63):
                    values[counter] = bad
                    with self.subTest(index=index, counter=counter, bad=bad), self.assertRaises(ValueError):
                        self.read()
                values[counter] = self.rows[index]["costs"]["sdk"][counter] + 1
                with self.subTest(index=index, counter=counter), self.assertRaisesRegex(ValueError, "exceeds"):
                    self.read()
                values[counter] = original

    def test_matching_invalid_xdr_is_rejected_by_field_type(self):
        row = self.rows[2]
        signer = addr(1)[4:]
        invocation = u32(0) + POOL[4:] + opaque(15, b"sum")[4:] + u32(0) + u32(0)
        obs = observation()
        obs["auth"] = [[encoded(signer), encoded(invocation)]]
        obs["events"] = [encoded(vec(POOL, vec(), VOID))]
        for values in row["costs"].values():
            values[7] = 56
            values[12] += 274
        # Malformed storage below should reach the host decoder without
        # introducing an unrelated unmetered write or deletion.
        obs["after"] = obs["before"]
        row.update(soro=obs, sdk=obs)
        self.read()
        bad = encoded(u32(0xffffffff))
        for field, obj, change in [
            ("Args", obs["inputs"], dict(args=encoded(vec()[:8] + u32(0xffffffff)))),
            ("Args", obs["inputs"], dict(args=encoded(vec(VOID) + VOID))),
            ("Args", obs["inputs"], dict(args=encoded(vec(u32(13) + u32(0xffffffff))))),
            ("Mock", obs["inputs"], dict(mocks=[encoded(vec())])),
            ("Outcome", obs, dict(expected=bad, outcome=bad)),
            ("Outcome", obs, dict(expected="success", outcome=encoded(vec(u32(17) + u32(0))))),
            ("Auth", obs, dict(auth=[[encoded(VOID), encoded(invocation)]])),
            ("Auth", obs, dict(auth=[[encoded(signer), encoded(invocation[:-4] + u32(1))]])),
            ("Event", obs, dict(events=[encoded(vec())])),
            ("Storage", obs["before"], dict(storage=obs["before"]["storage"] + [[encoded(addr(2)), encoded(VOID), 1]])),
            ("Storage", obs["after"], dict(storage=[[obs["after"]["storage"][0][0], encoded(u32(19) + bytes(36)), 1]])),
        ]:
            with self.subTest(field=field, change=change), patch.dict(obj, change):
                with self.assertRaisesRegex(ValueError, f"invalid paired evidence.*{field}"):
                    self.read()

    def test_matching_deployments_must_create_and_authorize_the_instance(self):
        row = self.rows[1]
        obs = row["soro"]
        self.reject_both(row, "pre-existing deployment", before=obs["after"])
        self.reject_both(row, "missing instance", after=obs["before"])
        self.reject_both(row, "invalid auth mode", inputs=dict(obs["inputs"], auth_mode="enforcing"))
        for auth in ([], deployment_auth(vec(VOID)), obs["auth"] * 2):
            self.reject_both(row, "deployment authorization", auth=auth)
        result = encoded(sc_u32(42))
        self.reject_both(row, "deployment result", outcome=result, expected=result)
        with patch.dict(row, costs=costs()), self.assertRaisesRegex(ValueError, "unmetered storage writes"):
            self.read()

    def test_matching_instances_must_identify_the_measured_wasm_and_code(self):
        stellar_asset = u32(19) + u32(1) + u32(0)
        other_wasm = u32(19) + u32(0) + b"\xff" * 32 + u32(0)
        for row, states in [(self.rows[1], ("after",)), (self.rows[2], ("before", "after"))]:
            for name in states:
                state = row["soro"][name]
                key, _, ttl = state["storage"][0]
                for executable in (stellar_asset, other_wasm):
                    other = dict(state, storage=[[key, encoded(executable), ttl]])
                    self.reject_both(row, "measured WASM instance", **{name: other})
        for row in self.rows[1:3]:
            for name in ("before", "after"):
                other = dict(row["soro"][name], code=[["f" * 64, 4095]])
                self.reject_both(row, "invalid root code", **{name: other})

    def test_matching_xdr_must_convert_to_host_values(self):
        def pairs(*keys):
            return u32(17) + u32(1) + u32(len(keys)) + b"".join(opaque(15, k) + VOID for k in keys)

        def stored(key, value):
            data = u32(6) + POOL[4:] + key + u32(1)
            return dict(storage=before["storage"] + [[encoded(data), encoded(value), 4095]])

        obs = observation(args=vec(pairs(b"a", b"b")))
        inputs, before = obs["inputs"], obs["before"]
        obs["events"] = [encoded(vec(POOL, vec(opaque(15, b"transfer")), VOID))]
        obs["after"] = before
        for values in self.rows[2]["costs"].values():
            values[7] = 72
            values[12] += 352
        self.rows[2].update(soro=obs, sdk=obs)
        self.read()

        bad = opaque(15, b"transfe!")
        duplicate = pairs(b"a", b"a")
        pool_id = u32(18) + u32(4) + bytes(32)  # Liquidity pool: valid XDR, unsupported by the host.
        instance = u32(19) + bytes(36) + duplicate[4:]
        for field, obj, change in [
            ("Args", inputs, dict(args=encoded(vec(vec(duplicate))))),
            ("Args", inputs, dict(args=encoded(vec(pairs(b"b", b"a"))))),
            ("Mock", inputs, dict(mocks=[encoded(vec(POOL, bad, vec(), VOID))])),
            ("Mock", inputs, dict(mocks=[encoded(vec(POOL, opaque(15, b"sum"), vec(), duplicate))])),
            ("Outcome", obs, dict(expected=encoded(pool_id), outcome=encoded(pool_id))),
            ("Event", obs, dict(events=[encoded(vec(POOL, vec(bad), VOID))])),
            ("Storage", before, stored(bad, VOID)),
            ("Storage", before, stored(VOID, vec(pool_id))),
            ("Storage", before, dict(storage=[[before["storage"][0][0], encoded(instance), 4095]])),
        ]:
            with self.subTest(field=field, change=change), patch.dict(obj, change):
                with self.assertRaisesRegex(ValueError, f"invalid paired evidence.*{field}"):
                    self.read()

    def test_host_checks_methods_and_nested_authorization_values(self):
        row = self.rows[2]
        with patch.dict(call_inventory(), {(self.case, row["scenario"]): ["@", "su!", "sum"]}):
            with patch.dict(row, method="su!"), self.assertRaisesRegex(ValueError, "invalid paired evidence.*Method"):
                self.read()

        obs = observation()
        row.update(soro=obs, sdk=obs)
        signer = addr(1)[4:]
        call = u32(0) + POOL[4:] + opaque(15, b"sum")[4:]
        invocation = call + u32(0) + u32(0)
        bad = opaque(15, b"bad!")
        for child in [invocation.replace(b"sum", b"su!"), call + u32(1) + vec(bad) + u32(0)]:
            auth = [[encoded(signer), encoded(call + u32(0) + u32(1) + child)]]
            with patch.dict(obs, auth=auth), self.assertRaisesRegex(ValueError, "invalid paired evidence.*Auth"):
                self.read()

        obs["auth"] = [[encoded(signer), encoded(invocation)]]
        credentials = signer + (1).to_bytes(8, "big") + u32(100)
        delegate = u32(1) + addr(2)[4:] + vec(bad) + u32(0)
        obs["inputs"].update(auth_mode="enforcing", auth_entries=[encoded(u32(1) + credentials + VOID + invocation)])
        self.read()
        for invalid in [u32(1) + credentials + vec(bad), u32(3) + credentials + VOID + delegate]:
            with patch.dict(obs["inputs"], auth_entries=[encoded(invalid + invocation)]):
                with self.assertRaisesRegex(ValueError, "invalid paired evidence.*Entry"):
                    self.read()

    def test_ledger_and_live_until_are_u32(self):
        obs = observation()
        self.rows[2].update(soro=obs, sdk=obs)
        key, value, _ = obs["before"]["storage"][0]
        for obj, change in [(obs["inputs"], dict(ledger=2**32)),
                            (obs["inputs"], dict(ttl_limits=[1, 1, 2**32])),
                            (obs["inputs"], dict(ttl_limits=[2, 1, 1])),
                            (obs["inputs"], dict(ttl_limits=[1, 2, 1])),
                            (obs["inputs"], dict(ledger=2**32 - 1, ttl_limits=[1, 1, 2])),
                            (obs["before"], dict(storage=[[key, value, 2**32]])),
                            (obs["after"], dict(code=[[None, 2**32]]))]:
            with patch.dict(obj, change), self.assertRaises(ValueError):
                self.read()

    def test_matching_impossible_resources_and_fees(self):
        row = self.rows[2]
        for index in range(12, 16):
            invalid = costs()["soro"]
            invalid[index] += 1
            with self.subTest(index=index), patch.dict(row, costs=dict(soro=invalid, sdk=invalid)):
                with self.assertRaisesRegex(ValueError, "wrong fees or rent"):
                    self.read()
        # CPU and read controls have correct fees, even at one instruction.
        for cpu, reads, fee in [(1, 2, 1), (2, 2, 1), (100_000, 0, 70), (100_000, 1, 70)]:
            invalid = [cpu, 150_000, 0, reads] + [0] * 8 + [fee, 0, 0, 0]
            with self.subTest(cpu=cpu, reads=reads), patch.dict(row, costs=dict(soro=invalid, sdk=invalid)):
                with self.assertRaisesRegex(ValueError, "impossible invocation resources"):
                    self.read()

    def test_committed_effects_require_metered_writes_rent_and_events(self):
        # An ordinary exact call with a growing instance, a recording nonce
        # and a 196-byte contract event. Both vectors pass host fee validation.
        row = self.rows[2]
        before, after, _ = deposit_effects()[1]
        obs = observation()
        obs.update(before=asdict(before), after=asdict(after),
                   events=[encoded(vec(POOL, vec(), opaque(13, bytes(136))))])
        row.update(soro=obs, sdk=obs)
        for side, measured in zip(("soro", "sdk"), REVIEWED_COSTS[DEPOSIT][1], strict=True):
            values = row["costs"][side] = measured.copy()
            values[7] = 196
            values[12] += 958
        self.read()
        with patch.dict(row["costs"], soro=self.rows[3]["costs"]["soro"]):
            with self.assertRaisesRegex(ValueError, "unmetered contract events"):
                self.read()
        for field, error in [(3, "footprint reads"), (4, "storage writes"), (6, "storage writes"),
                             (7, "contract events"), (8, "persistent rent"), (9, "persistent rent"),
                             (10, "temporary rent"), (11, "temporary rent")]:
            bad = row["costs"]["soro"].copy()
            bad[field] = 2 if field == 3 else bad[field] - 1
            with self.subTest(field=field), patch.dict(row["costs"], soro=bad, sdk=bad):
                with self.assertRaisesRegex(ValueError, error):
                    self.read()

    def test_ttl_only_bumps_and_deletes_have_different_costs(self):
        row = self.rows[2]
        obs = observation()
        row.update(soro=obs, sdk=obs)
        obs["after"]["storage"][0][2] += 1
        with self.assertRaisesRegex(ValueError, "persistent rent"):
            self.read()
        with patch.dict(row["costs"], soro=TTL_BUMP, sdk=TTL_BUMP):
            self.read()
            obs["after"]["code"][0][1] += 1
            with self.assertRaisesRegex(ValueError, "persistent rent"):
                self.read()

        obs = observation()
        key = u32(6) + POOL[4:] + opaque(15, b"item") + u32(1)
        obs["before"]["storage"].append([encoded(key), encoded(VOID), 4095])
        row.update(soro=obs, sdk=obs)
        with self.assertRaisesRegex(ValueError, "storage writes"):
            self.read()
        # Deletion occupies a footprint slot but writes zero final bytes.
        delete = [100000, 150000, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0, 4133, 0, 0, 0]
        with patch.dict(row["costs"], soro=delete, sdk=delete):
            self.read()
            # Rolled-back attempts can also have a nonempty write footprint.
            failed = observation(success=False, outcome=u32(2) + u32(0) + u32(1))
            row.update(soro=failed, sdk=failed)
            self.read()

    def test_matching_hosts_cannot_shorten_ttls_or_keep_expired_temporary_data(self):
        obs = observation()
        self.rows[2].update(soro=obs, sdk=obs)
        obs["inputs"]["ledger"] = 10
        for state in ("before", "after"):
            obs[state]["storage"].append(list(recording_nonce(1, 123, 10)))
        self.read()  # Live through ledger 10, inclusive.
        with patch.dict(obs["inputs"], ledger=11), self.assertRaisesRegex(ValueError, "expired temporary"):
            self.read()
        for field, error in [("storage", "instance"), ("code", "code")]:
            entry = obs["after"][field][0]
            entry[-1] -= 1
            with self.assertRaisesRegex(ValueError, f"shortened {error} TTL"):
                self.read()
            entry[-1] += 1

    def test_missing_measurements_and_false_provenance(self):
        for side in ("soro", "sdk"):
            for counter in (0, 1, 12):
                values = self.rows[2]["costs"][side]
                original = values[counter]
                values[counter] = 0
                with self.subTest(side=side, counter=counter), self.assertRaisesRegex(ValueError, "missing"):
                    self.read()
                values[counter] = original
        for obj, key, bad in [(self.rows[0], "host", "31"), (self.module, "revision", "0" * 40),
                              (self.rows[2]["sdk"], "rollback", True),
                              (self.rows[2]["sdk"], "outcome", encoded(addr(2))),
                              (self.rows[2]["soro"]["inputs"], "args", encoded(vec(addr(1)))),
                              (self.rows[2]["soro"]["inputs"], "limits", None),
                              (self.rows[2]["soro"]["after"], "storage", []),
                              (self.rows[2]["soro"]["after"], "code", [[None, 4094]])]:
            old = obj[key]
            obj[key] = bad
            with self.subTest(field=key), self.assertRaises(ValueError):
                self.read()
            obj[key] = old
        for protocol in (1, 28, 31):
            self.module.update(protocol=protocol, sdk_protocol=protocol)
            with self.assertRaisesRegex(ValueError, "protocol mismatch"):
                self.read()

    def test_snapshot_references_preserve_both_sides_and_check_rollback(self):
        init, failed = self.rows[1:3]
        init["sdk"].update(before=0, after=1)
        for side in ("soro", "sdk"):
            failed[side] = dict(observation(success=False, outcome=u32(2) + u32(0) + u32(1)),
                                before=1, after=1)
        failed["soro"]["after"] = dict(storage=[0], code=[[None, 4095]])
        run = self.read()
        a, b = run.calls[:2]
        self.assertIs(a.soro.after.storage[0], b.soro.after.storage[0])
        self.assertIs(a.sdk.after, b.soro.before)
        self.assertIs(b.soro.before, b.sdk.after)
        self.assertEqual(b.sdk.after.code, [(None, 4095)])
        # Both deployments are individually possible; the new instance
        # expires one ledger earlier on the SDK side.
        init["sdk"]["after"] = deepcopy(init["soro"]["after"])
        init["sdk"]["after"]["storage"][0][2] -= 1
        with self.assertRaisesRegex(ValueError, "different outcomes or effects"):
            self.read()
        init["sdk"]["after"] = 1
        for side in ("soro", "sdk"):
            failed[side]["after"] = 0
        with self.assertRaisesRegex(ValueError, "failed rollback"):
            self.read()

    def test_snapshot_references_are_local_and_backward_only(self):
        first = self.rows[1]["soro"]
        for bad in (0, -1, True, 0.0, "0", None):
            with self.subTest(ref=bad), patch.dict(first, before=bad), self.assertRaises(ValueError):
                self.read()
            with self.subTest(entry=bad), patch.dict(first["before"], storage=[bad]), self.assertRaises(ValueError):
                self.read()
        self.suite(self.case, self.rows[1]["scenario"], "alloc::second")
        self.rows[-1:-1] = [dict(deepcopy(row), scenario="alloc::second") for row in self.rows[1:3]]
        self.rows[-1].update(calls=5, constructors=2)
        self.read()
        self.rows[4]["soro"]["before"] = 0
        with self.assertRaisesRegex(ValueError, "unknown snapshot reference"):
            self.read()

    def test_agreement_on_failed_rollback_is_still_a_failure(self):
        for side in ("soro", "sdk"):
            self.rows[2][side] = observation(success=False, outcome=u32(2) + u32(0) + u32(1))
        self.read()
        for side in ("soro", "sdk"):
            self.rows[2][side]["after"]["code"][0][1] += 1
        with self.assertRaisesRegex(ValueError, "failed rollback"):
            self.read()

    def test_auth_inputs_are_required_and_compared_before_effects(self):
        a, b = (self.rows[2][side]["inputs"] for side in ("soro", "sdk"))
        for key in ("auth_mode", "auth_entries"):
            with patch.dict(a), self.assertRaisesRegex(ValueError, "invalid Inputs fields"):
                del a[key]
                self.read()
        for bad in ("unknown", "recording_root"):
            with patch.dict(a, auth_mode=bad), self.assertRaisesRegex(ValueError, "invalid auth mode"):
                self.read()
        with patch.dict(a, auth_entries=[encoded(VOID)]), self.assertRaisesRegex(ValueError, "entries in recording"):
            self.read()
        a["auth_mode"] = "enforcing"
        with self.assertRaisesRegex(ValueError, "different inputs"):
            self.read()
        b["auth_mode"] = "enforcing"
        a["auth_entries"] = b["auth_entries"] = [encoded(b"bad")]
        with self.assertRaisesRegex(ValueError, "invalid XDR"):
            self.read()
        a["auth_entries"] = b["auth_entries"] = [encoded(VOID)]
        with self.assertRaisesRegex(ValueError, "invalid paired evidence.*Entry"):
            self.read()
        a["auth_entries"] = b["auth_entries"] = self.credentials()[:2]
        self.read()
        b["auth_entries"] = a["auth_entries"][::-1]
        with self.assertRaisesRegex(ValueError, "different inputs"):
            self.read()

    def credentials(self):
        source = ROOT / "examples/soroban-examples/modular_account/modular_account.test.soro"
        entries = re.findall(r'auth_entries\(hex\("(\w+)"', source.read_text())
        return [encoded(bytes.fromhex(entry)) for entry in entries]

    def callbacks(self):
        self.case = self.rows[0]["filter"] = self.module["case"] = STELLAR["modular-account"]
        names = [self.case + "::test::test" + suffix for suffix in
                 ("", "_empty_delegates_is_rejected", "_unknown_delegate_is_rejected")]
        self.suite(self.case, *names)
        self.rows[1:-1] = [
            dict(self.call(i, op), scenario=name, probe=costs() if i else None)
            for name in names for i, op in enumerate(("__constructor", "__check_auth"))
        ]
        for i, entry in enumerate(self.credentials()):
            init, row = self.rows[1 + 2 * i:3 + 2 * i]
            for values in row["probe"].values():
                values[0] += 10_000
                values[1] += 1_000
                values[12] += 7
            account = xdr(entry)[4:40]
            target = account[4:].hex()
            probe = (4 if i == 2 else 3).to_bytes(32, "big").hex()
            deploy = observation(args=vec(vec(addr(1))))
            deploy["inputs"]["target"] = target
            deploy["before"]["storage"] = [mock_instance(int(probe, 16), PROBE_CODE, 4095)]
            for state in (deploy["before"], deploy["after"]):
                state["code"].append([PROBE_CODE, 4095])
            deploy["after"]["storage"] = deploy["before"]["storage"] + [
                [instance_key(target), encoded(u32(19) + bytes(40)), 4095]]
            call = observation(args=vec(u32(18) + account), success=i == 0,
                               outcome=VOID if i == 0 else u32(2) + u32(9) + u32(6))
            call["inputs"].update(target=probe, auth_mode="enforcing", auth_entries=[entry])
            call.update(before=deepcopy(deploy["after"]), after=deepcopy(deploy["after"]))
            if i == 0:
                empty, approved = delegate_instances(u32(18) + account, 3)
                for state in (deploy["before"], deploy["after"], call["before"]):
                    state["storage"].insert(0, empty)
                call["after"]["storage"].insert(0, approved)
                # Use the measured vectors: the outer invocation writes a
                # temporary nonce in addition to the callback's own work.
                row["costs"] = dict(
                    soro=[277686, 301515, 0, 5, 1, 0, 352, 0, 1015560, 1, 0, 0, 16897, 12338, 0, 1028],
                    sdk=[422463, 1353980, 0, 5, 1, 0, 352, 0, 1015560, 1, 0, 0, 16998, 12338, 0, 1028])
                row["probe"] = dict(
                    soro=[383669, 383110, 0, 8, 2, 0, 424, 0, 1015560, 1, 7200, 1, 23673, 12338, 2577, 1028],
                    sdk=[528446, 1435575, 0, 8, 2, 0, 424, 0, 1015560, 1, 7200, 1, 23774, 12338, 2577, 1028])
                call["auth"] = [[encoded(account), encoded(xdr(entry)[-104:])]]
                key = u32(6) + account + u32(21) + (1).to_bytes(8, "big") + u32(0)
                call["after"]["storage"].append([encoded(key), encoded(VOID), 100])
            init.update(costs=costs(), soro=deploy, sdk=deepcopy(deploy))
            row.update(soro=call, sdk=deepcopy(call))
        self.rows[-1].update(calls=6, constructors=3)
        self.read()
        return names

    def test_callback_must_fit_inside_the_metered_probe_on_each_host(self):
        self.callbacks()
        invalid = self.rows[2]["probe"]["sdk"].copy()
        invalid[12] += 1
        with patch.dict(self.rows[2]["probe"], sdk=invalid):
            with self.assertRaisesRegex(ValueError, "probe sdk Costs.*wrong fees"):
                self.read()
        for row in self.rows[2:-1:2]:
            with patch.dict(row, costs=row["probe"], probe=row["costs"]):
                with self.assertRaisesRegex(ValueError, "callback outside probe"):
                    self.read()
            for metric in (0, 1):
                # Keep both Soro <= SDK inequalities intact while removing
                # the wrapper overhead from just one host and one metric.
                for side, field, other in (("soro", "probe", "costs"), ("sdk", "costs", "probe")):
                    values = row[field][side].copy()
                    values[metric] = row[other][side][metric]
                    with self.subTest(side=side, metric=metric), patch.dict(row[field], {side: values}):
                        with self.assertRaisesRegex(ValueError, "callback outside probe"):
                            self.read()
                with patch.dict(row["probe"], sdk=row["probe"]["sdk"].copy()):
                    row["probe"]["sdk"][metric] = STOCK[metric] + 1
                    with self.assertRaisesRegex(ValueError, "wrong budget evidence"):
                        self.read()

    def test_probe_footprint_includes_callback_without_double_counting(self):
        self.callbacks()
        row = self.rows[2]
        for side in ("soro", "sdk"):
            row["costs"][side][3] = row["probe"][side][3] = 5
        self.read()
        # Memory reads do not affect fees. Preserve both cross-host inequalities.
        row["probe"]["soro"][3] = 2
        with self.assertRaisesRegex(ValueError, "callback outside probe"):
            self.read()
        row["probe"]["soro"][3] = 5
        for metric in range(2, 12):
            child = row["costs"]["sdk"].copy()
            child[metric] = row["probe"]["sdk"][metric] + 1
            with self.subTest(metric=metric), patch.dict(row["costs"], sdk=child):
                with self.assertRaisesRegex(ValueError, "callback outside probe"):
                    self.read()

    def test_callback_must_record_and_pay_for_the_delegates_write(self):
        self.callbacks()
        row = self.rows[2]
        # A rejected invocation's fee-consistent vector omits the delegate write.
        with patch.dict(row["costs"], soro=self.rows[4]["costs"]["soro"]):
            with self.assertRaisesRegex(ValueError, "unmetered storage writes"):
                self.read()
        for side in ("soro", "sdk"):
            row[side]["after"]["storage"][0] = row[side]["before"]["storage"][0]
        with self.assertRaisesRegex(ValueError, "wrong delegate contexts"):
            self.read()

    def test_matching_hosts_cannot_substitute_probe_or_credentials(self):
        self.callbacks()
        for i, row in enumerate(self.rows[2:-1:2]):
            init = self.rows[1 + 2 * i]
            other = self.rows[4 if not i else 2]["soro"]
            for change in [dict(target=init["soro"]["inputs"]["target"]), dict(args=encoded(vec(addr(9)))),
                           dict(auth_mode="recording", auth_entries=[]), dict(auth_entries=[]),
                           dict(auth_entries=other["inputs"]["auth_entries"])]:
                with patch.dict(row["soro"]["inputs"], change), patch.dict(row["sdk"]["inputs"], change):
                    with self.subTest(i=i, change=change), self.assertRaisesRegex(ValueError, "wrong protected inputs"):
                        self.read()
            with patch.dict(row["soro"], auth=other["auth"]), patch.dict(row["sdk"], auth=other["auth"]):
                with self.assertRaisesRegex(ValueError, "wrong protected authorization"):
                    self.read()
            with patch.dict(init["soro"]["inputs"], args=encoded(vec(vec(addr(2))))), \
                    patch.dict(init["sdk"]["inputs"], args=encoded(vec(vec(addr(2))))):
                with self.assertRaisesRegex(ValueError, "wrong account deployment"):
                    self.read()

    def test_callback_checks_the_account_and_the_outer_probe(self):
        self.callbacks()
        init, call = self.rows[1:3]
        account = init["soro"]["inputs"]["target"]
        probe = call["soro"]["inputs"]["target"]
        for target, reason in [(account, "measured WASM instance"), (probe, "protected probe executable")]:
            with self.subTest(target=target), patch.object(self, "rows", deepcopy(self.rows)):
                for row in self.rows[1:3]:
                    for side in ("soro", "sdk"):
                        for state in ("before", "after"):
                            entries = row[side][state]["storage"]
                            for i, (k, _, ttl) in enumerate(entries):
                                if k == instance_key(target):
                                    entries[i] = mock_instance(int(target, 16), "f" * 64, ttl)
                with self.assertRaisesRegex(ValueError, reason):
                    self.read()

    def test_each_callback_and_envelope_including_both_rejections(self):
        names = self.callbacks()
        with patch.dict(self.module, protocol=28, sdk_protocol=28), self.assertRaisesRegex(ValueError, "protocol"):
            self.read()
        for row in self.rows[2:-1:2]:
            with self.subTest(scenario=row["scenario"]):
                for field in ("costs", "probe"):
                    counters = row[field]["soro"]
                    previous, counters[15] = counters[15], row[field]["sdk"][15] + 1
                    with self.assertRaisesRegex(ValueError, "exceeds"):
                        self.read()
                    counters[15] = previous
                probe, row["probe"] = row["probe"], None
                with self.assertRaisesRegex(ValueError, "probe coverage"):
                    self.read()
                row["method"] = "protected"
                with self.assertRaisesRegex(ValueError, "__check_auth.*protected"):
                    self.read()
                self.reject_matching_inventory(row["scenario"])
                row.update(method="__check_auth", probe=probe)
        self.rows.pop(-2)
        self.rows[-1]["calls"] = 5
        with self.assertRaisesRegex(ValueError, "__check_auth.*got None"):
            self.read()
        self.reject_matching_inventory(names[-1])
        self.rows.pop(-2)
        self.rows[-1].update(calls=4, constructors=2)
        with self.assertRaisesRegex(ValueError, "scenario inventory"):
            self.read()
        self.suite(self.case, *names[:2])
        with self.assertRaisesRegex(ValueError, "incomplete Stellar scenario inventory"):
            self.read()
        del call_inventory()[self.case, names[-1]]
        with self.assertRaisesRegex(ValueError, "incomplete Stellar scenario inventory"):
            self.read()

    def approved_trace(self, key, effects):
        for i, (row, (args, mocks, result), (before, after, auth)) in enumerate(
                zip(self.rows[1:-1], TRACES[key], effects, strict=True)):
            for side, costs in zip(("soro", "sdk"), REVIEWED_COSTS[key][i], strict=True):
                row["costs"][side] = costs.copy()
                failed = side == "sdk" and i == key[2]
                obs = observation(args=args, outcome=EXHAUSTED if failed else result, success=not failed)
                obs["inputs"]["mocks"] = list(map(encoded, mocks))
                if key == LIQUIDITY:
                    obs["inputs"].update(ledger=1, timestamp=1918465537)
                    if i == 0:
                        obs["expected"] = "success"
                obs["exceeded"][0] = failed and key == DEPOSIT
                obs.update(auth=auth.copy(), before=asdict(before), after=asdict(before if failed else after))
                row[side] = obs
        self.rows[-1].update(calls=len(effects), approved=1)
        return self.rows[key[2] + 1]

    def deposit(self):
        self.case, scenario, _, method = DEPOSIT
        self.suite(self.case, scenario)
        self.module.update(case=self.case, sdk=APPROVALS[DEPOSIT], upstream="e"*64)
        self.rows[0].update(filter=self.case, local=scenario)
        self.rows[1:4] = [dict(self.call(i, op), scenario=scenario)
                          for i, op in enumerate(("__constructor", method, method))]
        last = self.approved_trace(DEPOSIT, deposit_effects())
        root = observation(outcome=MERKLE_ROOT)
        root.update(before=deepcopy(last["soro"]["after"]), after=deepcopy(last["soro"]["after"]))
        last.update(disposition="APPROVED_DIFFERENCE", control=dict(
            method="get_merkle_root",
            implementation=self.module["soro"], observation=root, costs=DIAGNOSTIC_COSTS[DEPOSIT].copy(),
            recording_nonce=SECOND_DEPOSIT_NONCE))
        self.read()
        return last

    def test_deposit_checks_both_actual_arguments_even_when_they_agree(self):
        self.deposit()
        for depositor, commitment in ((7, b"\1" + bytes(30) + b"\7"), (6, bytes(32))):
            for row in self.rows[2:4]:
                for side in ("sdk", "soro"):
                    row[side]["inputs"]["args"] = encoded(vec(addr(depositor), opaque(13, commitment)))
            with self.assertRaisesRegex(ValueError, "approved inputs"):
                self.read()

    def test_deposit_requires_rollback_auth_storage_root_and_budget(self):
        row = self.deposit()
        d = row["control"]
        for obj, field, bad in [
            (d, "recording_nonce", None), (d["observation"], "outcome", encoded(VOID)),
            (row["soro"], "expected", encoded(VOID)), (row["soro"], "auth", []),
            (row["soro"]["after"], "storage", []), (row["sdk"], "success", True),
            (row["sdk"], "rollback", False), (row["sdk"]["after"], "code", [[None, 4096]]),
            (row["sdk"], "exceeded", [False] * 4), (row["sdk"], "outcome", encoded(u32(2) + bytes(8))),
        ]:
            old = obj[field]
            obj[field] = bad
            with self.subTest(field=field), self.assertRaises(ValueError):
                self.read()
            obj[field] = old

    def test_diagnostic_cannot_reference_the_scenario_snapshots(self):
        diagnostic = self.deposit()["control"]["observation"]
        with patch.dict(diagnostic, before=0), self.assertRaisesRegex(ValueError, "invalid State fields"):
            self.read()
        with patch.dict(diagnostic["before"], storage=[0]), self.assertRaisesRegex(ValueError, "expected tuple"):
            self.read()

    def test_approved_deposit_is_required_and_does_not_cover_the_first(self):
        self.deposit()
        with patch.dict(self.rows[2], method="get_merkle_root"):
            self.reject_matching_inventory(DEPOSIT[1])
        # Only the reviewed writes after SDK exhaustion are covered.
        self.rows[3]["costs"]["soro"][4] = 3
        with self.assertRaisesRegex(ValueError, "approved costs"):
            self.read()
        self.rows[3]["costs"]["soro"][4] = 2
        self.rows[2]["costs"]["soro"][4] = 3
        with self.assertRaises(ValueError):
            self.read()
        self.rows[2]["costs"]["soro"][4] = 2
        self.rows[3]["costs"]["soro"][0] = self.rows[3]["costs"]["sdk"][0]
        with self.assertRaises(ValueError):
            self.read()
        self.rows.pop(3)
        self.rows[-1].update(calls=2, approved=0)
        with self.assertRaisesRegex(ValueError, "wrong call"):
            self.read()
        # A changed call inventory cannot move the approval or make it optional.
        call_inventory()[DEPOSIT[:2]] = ["@", "deposit"]
        with self.assertRaisesRegex(ValueError, "required trace"):
            self.read()
        self.rows[2]["disposition"] = "APPROVED_DIFFERENCE"
        self.rows[-1]["approved"] = 1
        with self.assertRaisesRegex(ValueError, "wrong disposition"):
            self.read()

    def test_first_deposit_cannot_already_contain_both_leaves(self):
        second = self.deposit()
        two = second["soro"]["after"]["storage"][-1]
        for side in ("soro", "sdk"):
            self.rows[2][side]["after"]["storage"][-1] = two
            second[side]["before"]["storage"][-1] = two
        second["sdk"]["after"]["storage"][-1] = two
        # Even reporting the larger write and growth must fail the state pin.
        for costs in self.rows[2]["costs"].values():
            costs[6] += 40
            costs[8] *= 2
        with self.assertRaisesRegex(ValueError, "approved state"):
            self.read()

    def test_matching_replacement_nonce_does_not_identify_the_reviewed_deposit(self):
        second = self.deposit()
        diagnostic = second["control"]
        key = u32(6) + addr(6)[4:] + u32(21) + bytes(12)
        nonce = (encoded(key), encoded(VOID), 6_311_999)
        diagnostic["recording_nonce"] = nonce
        root = diagnostic["observation"]
        for state in (second["soro"]["after"], root["before"], root["after"]):
            state["storage"][-2] = nonce
        with self.assertRaises(ValueError):
            self.read()

    def liquidity(self):
        self.case, scenario, _, _ = LIQUIDITY
        self.suite(self.case, scenario, suite="amm")
        for name in ("paired-soro.txt", "aquarius-markers.txt"):
            (self.root / "conformance" / name).write_bytes((ROOT / "conformance" / name).read_bytes())
        soro = soro_hashes(self.root / "conformance")[self.case]
        (self.root / "conformance/aquarius-sdk30.txt").write_text(f"{self.case}\t{APPROVALS[LIQUIDITY]}\n")
        self.module.update(case=self.case, suite="amm", revision=revision("amm", self.case),
                           sdk=APPROVALS[LIQUIDITY], soro=soro,
                           upstream=marker_hashes(self.root / "conformance", "aquarius")[self.case][0],
                           full=[10, 20], core=[8, 9], linker=probe(costs()))
        self.rows[0]["filter"] = self.case
        methods = ["__constructor", "init_admin", "set_pools_plane", "get_liquidity", "get_pools_plane"]
        self.rows[1:-1] = [dict(self.call(i, op), scenario=scenario) for i, op in enumerate(methods)]
        row = self.approved_trace(LIQUIDITY, liquidity_effects())
        raised = deepcopy(row["soro"])
        raised["inputs"]["limits"][0] *= 4
        row.update(disposition="APPROVED_DIFFERENCE", control=dict(
            method="get_liquidity",
            implementation=self.module["sdk"], observation=raised,
            costs=DIAGNOSTIC_COSTS[LIQUIDITY].copy(), recording_nonce=None))
        self.read(suites=("amm",))
        return row

    def test_aquarius_cannot_drop_recovery_from_both_inputs(self):
        self.liquidity()
        self.rows.pop(-2)
        self.rows[-1]["calls"] -= 1
        self.reject_matching_inventory(LIQUIDITY[1], ("amm",))

    def test_approved_liquidity_requires_the_exact_pool_and_raised_reference(self):
        row = self.liquidity()
        with patch.dict(self.module["linker"]["costs"], sdk=costs()["sdk"][:12] + [141, 0, 0, 0]):
            with self.assertRaisesRegex(ValueError, "linker sdk Costs.*wrong fees"):
                self.read(suites=("amm",))
        with patch.dict(row["control"], costs=row["control"]["costs"][:12] + [1, 0, 0, 0]):
            with self.assertRaisesRegex(ValueError, "wrong diagnostic costs"):
                self.read(suites=("amm",))
        raised = row["control"]["observation"]
        raised["inputs"]["limits"][0] = STOCK[0]
        with self.assertRaisesRegex(ValueError, "limits"):
            self.read(suites=("amm",))
        raised["inputs"]["limits"][0] *= 4
        for obs in (row["soro"], row["sdk"], raised):
            obs["inputs"]["mocks"] = []
        with self.assertRaisesRegex(ValueError, "approved inputs"):
            self.read(suites=("amm",))

    def test_plane_setup_requires_admin_authorization(self):
        self.liquidity()
        for side in ("soro", "sdk"):
            self.rows[3][side]["auth"] = []
        with self.assertRaisesRegex(ValueError, "approved effects"):
            self.read(suites=("amm",))

    def test_plane_recovery_cannot_extend_code_ttl(self):
        self.liquidity()
        for side in ("soro", "sdk"):
            self.rows[5][side]["after"]["code"][0] = (None, 3_110_402)
        with self.assertRaisesRegex(ValueError, "persistent rent"):
            self.read(suites=("amm",))
        # Retain the independent decision check even if rent is supplied.
        self.rows[5]["costs"] = self.rows[2]["costs"]
        with self.assertRaisesRegex(ValueError, "approved state"):
            self.read(suites=("amm",))

    def test_stock_liquidity_requires_measured_cpu_and_reads(self):
        row = self.liquidity()
        for cpu, reads in ((True, False), (False, True), (True, True)):
            costs = deepcopy(row["costs"])
            for side, value in (("soro", 1), ("sdk", 2)):
                if cpu:
                    row["costs"][side][0] = value
                if reads:
                    row["costs"][side][3] = 0
            with self.subTest(cpu=cpu, reads=reads), self.assertRaisesRegex(ValueError, "approved costs"):
                self.read(suites=("amm",))
            row["costs"] = costs

    def check_reviewed_trace(self, key, suites):
        calls = self.read(suites=suites).calls
        # Exercise the decision checks independently of pair equality.
        def check_observation(obs, costs):
            for j in range(16):
                costs[j] += 1
                with self.subTest(counter=j), self.assertRaisesRegex(ValueError, "costs"):
                    check_decision(key, calls)
                costs[j] -= 1
            bad = dict(auth=[] if obs.auth else calls[0].soro.auth, events=[encoded(vec())],
                       upgrade="a" * 64, expected="test")
            for field, value in bad.items():
                with self.subTest(field=field), patch.object(obs, field, value), self.assertRaises(ValueError):
                    check_decision(key, calls)
            for phase in ("before", "after"):
                state = getattr(obs, phase)
                for field in ("storage", "code"):
                    entries = getattr(state, field)
                    for j, entry in enumerate(entries):
                        entries[j] = (*entry[:-1], entry[-1] + 1)
                        with self.subTest(phase=phase, field=field, ttl=j), self.assertRaises(ValueError):
                            check_decision(key, calls)
                        entries[j] = entry

        for call in calls:
            with self.subTest(call=call.ordinal, side="soro"):
                check_observation(call.soro, call.costs.soro)
            with self.subTest(call=call.ordinal, side="sdk"):
                check_observation(call.sdk, call.costs.sdk)
            if call.control:
                with self.subTest(call=call.ordinal, side="diagnostic"):
                    check_observation(call.control.observation, call.control.costs)

    def test_deposit_review_covers_setup_effects_ttls_and_all_meters(self):
        self.deposit()
        self.check_reviewed_trace(DEPOSIT, NATIVE)

    def test_liquidity_review_covers_setup_effects_ttls_and_all_meters(self):
        self.liquidity()
        self.check_reviewed_trace(LIQUIDITY, ("amm",))

    def test_enforced_auth_is_an_ordered_subset_at_every_level(self):
        def invoke(name, *children, args=vec()):
            return (u32(0) + POOL[4:] + opaque(15, name)[4:] + args[8:]
                    + u32(len(children)) + b"".join(children))

        def grant(signer, root, kind=1):
            return encoded(u32(kind) + addr(signer)[4:] + (1).to_bytes(8, "big") + u32(100) + VOID + root)

        def auth(signer, root):
            return [encoded(addr(signer)[4:]), encoded(root)]

        def root(*children):
            return invoke(b"sum", invoke(b"transfer", *children))

        unused, a, b = invoke(b"unused"), invoke(b"a"), invoke(b"b")
        entries = [grant(3, unused), grant(1, root(unused, a, unused, b), 2), grant(2, a)]
        used = [auth(1, root(a, b)), auth(2, a)]
        obs = observation()
        self.rows[2].update(soro=obs, sdk=obs)
        obs["auth"] = used
        self.read()  # Recording mode needs no supplied entries.
        obs["inputs"].update(auth_mode="enforcing", auth_entries=entries)
        self.read()
        for bad in [[], entries[::-1], [encoded(u32(0) + root(a, b)), entries[2]]]:
            with patch.dict(obs["inputs"], auth_entries=bad), self.assertRaisesRegex(ValueError, "EnforcedAuth"):
                self.read()
        for bad in [used[::-1], used * 2, [auth(2, root(a, b))], [auth(1, invoke(b"other"))],
                    [auth(1, root(a, a))], [auth(1, root(b, a))], [auth(1, invoke(b"sum", a))],
                    [auth(1, root(invoke(b"a", args=vec(VOID))))]]:
            with patch.dict(obs, auth=bad), self.assertRaisesRegex(ValueError, "EnforcedAuth"):
                self.read()

    def test_deployment_auth_and_rejected_enforcing_call(self):
        deploy = observation(deployment=True)
        self.rows[1].update(soro=deploy, sdk=deploy)
        deploy["inputs"]["auth_mode"] = "recording_root"
        self.read()
        with patch.dict(deploy["inputs"], auth_mode="enforcing"), self.assertRaisesRegex(ValueError, "invalid auth mode"):
            self.read()

        # The host converts a legacy create to V2 with empty constructor args.
        signer, create = deploy["auth"][0]
        legacy = u32(1) + xdr(create)[4:-8] + u32(0)
        entry = encoded(u32(1) + xdr(signer) + (1).to_bytes(8, "big") + u32(100) + VOID + legacy)
        obs = observation()
        self.rows[2].update(soro=obs, sdk=obs)
        obs["inputs"].update(auth_mode="enforcing", auth_entries=[entry])
        obs["auth"] = deploy["auth"]
        self.read()
        with patch.dict(obs, auth=deployment_auth(vec(VOID))), self.assertRaisesRegex(ValueError, "EnforcedAuth"):
            self.read()
        denied = observation(success=False, outcome=u32(2) + u32(9) + u32(6))
        denied["inputs"].update(auth_mode="enforcing", auth_entries=[entry])
        self.rows[2].update(soro=denied, sdk=denied)
        self.read()  # The rejected call supplied an entry but committed no authorization.
        denied["auth"] = deploy["auth"]
        with self.assertRaisesRegex(ValueError, "authenticated entries after rollback"):
            self.read()

    def test_protected_nonce_must_be_new_and_match_the_credentials(self):
        self.callbacks()
        call = self.rows[2]["soro"]
        self.rows[2]["sdk"] = call
        storage = call["after"]["storage"]
        key, value, ttl = nonce = next(e for e in storage if e[2] == 100)
        rest = [e for e in storage if e != nonce]
        wrong_key = encoded(xdr(key)[:-12] + (2).to_bytes(8, "big") + u32(0))
        # A different four-byte value leaves the rent bound unchanged.
        for bad in [[], [[wrong_key, value, ttl]], [[key, value, 1]], [[key, encoded(u32(20)), ttl]]]:
            with patch.dict(call["after"], storage=rest + bad), self.assertRaisesRegex(ValueError, "nonce"):
                self.read()
        with patch.dict(call["after"], storage=rest + [[key, encoded(addr(1)), ttl]]):
            with self.assertRaisesRegex(ValueError, "unmetered storage writes"):
                self.read()
        call["before"]["storage"].append(nonce)
        for side in ("soro", "sdk"):
            for state in ("before", "after"):
                self.rows[1][side][state]["storage"].append(nonce)
        with self.assertRaisesRegex(ValueError, "nonce"):
            self.read()
