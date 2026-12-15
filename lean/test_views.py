"""Negative replay and linked-effect checks for shared access control."""
import os
from pathlib import Path
import subprocess
import tempfile
import unittest

from lean import views


class ViewReplay(unittest.TestCase):
    def test_source_key_and_absent_branch(self):
        soro = os.environ.get("SORO", "target/debug/soro")
        source = Path("examples/openzeppelin/rwa/compliance_max_balance.soro")
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            env = views.prepare(soro, root)
            artifact = root / "original.wasm"
            subprocess.run([soro, "build", source, "--out", artifact], check=True)
            data = artifact.read_bytes()

            def check(proof, expected=None):
                result = subprocess.run(["lean", "-DwarningAsError=true", "--stdin"],
                                        input=proof, env=env, text=True, capture_output=True)
                if expected is None:
                    self.assertEqual(result.returncode, 0, result.stdout)
                else:
                    self.assertNotEqual(result.returncode, 0)
                    self.assertIn(expected, result.stdout)

            interface = views.translation.interface(soro, source, artifact, data)
            proof = views.admin(soro, source, data, interface)
            literal = subprocess.check_output(
                [soro, "emit-lean", source, "--checked-export", "name"], text=True)
            self.assertEqual(proof.count(literal), 1)
            code = bytes([66, 4, 66, 132, 128, 128, 128, 128, 2, 16, 0])
            for needle, pos, value in [(b"MaxBalanceModule", 0, ord("N")),
                                       (code, 1, 2), (code, 8, 1), (code, 10, 1)]:
                self.assertEqual(data.count(needle), 1)
                changed = bytearray(data)
                changed[data.index(needle) + pos] = value
                check(f"""import LiteralExport
set_option maxRecDepth 65536
example : (ExportSlice.directory {list(views.metadata(data))} {list(changed)}).any
    (LiteralExport.image {literal} 0 0) = false := by decide +kernel
""")
            check(f"""import LiteralExport
set_option maxRecDepth 65536
example : (ExportSlice.directory {list(views.metadata(data))} {list(data)}).any
    (LiteralExport.image {literal.replace("MaxBalanceModule", "Other")} 0 0) = false :=
  by decide +kernel
""")
            self.assertEqual(proof.count("end OnlyAdmin"), 1)
            auth_cases = """
def gate (x : Input) : SoroM Address := do
  enter x
  eval source (entry (caller x)).helper
def adminLoc := Location.mk 2 "#Admin" []
def pre (value : Option Val) (allow : List Address) : State := {
  linked := true, allowed := allow, cells := fun _ k => if k == adminLoc then value else none }
def chief := some (Val.text "Address" "chief")
def allowed := pre chief ["chief"]
def setterInput := Input.setRole "manager" "root"
def transfer := Input.transfer "next" 27
#guard ((gate setterInput).run (pre none [])).map Prod.fst == .error (.contract .err_AdminNotSet)
#guard (gate setterInput).attempted (pre none []) == [.read adminLoc]
#guard ((gate transfer).run (pre (some (.text "Symbol" "chief")) ["chief"])).map Prod.fst ==
  .error .decode
#guard ((gate transfer).run (pre chief ["next"])).map Prod.fst == .error .unauthorized
#guard ((gate .renounce).run allowed).map Prod.fst == .ok "chief"
#guard (gate .renounce).attempted allowed ==
  [.read adminLoc,.auth "contract" "renounce_admin" "chief" false []]
#guard (gate setterInput).attempted allowed ==
  [.read adminLoc,.auth "contract" "set_role_admin" "chief" false
    [.text "Symbol" "manager",.text "Symbol" "root"]]
#guard (gate transfer).attempted allowed ==
  [.read adminLoc,.auth "contract" "transfer_admin_role" "chief" false
    [.text "Address" "next",.number "u32" 27]]
def roleLoc := Location.mk 1 "RoleAdmin" [.text "Symbol" "manager"]
def change := entry_set_role_admin "manager" "root"
def prior (v : Val) : State := {allowed with
  cells := fun _ k => if k == roleLoc then some v else if k == adminLoc then chief else none}
def observations (old : String) : List Observation :=
  (gate setterInput).attempted allowed ++ [.read roleLoc,.write roleLoc (some (.text "Symbol" "root")),
    .event [.text "Symbol" "role_admin_changed",.text "Symbol" "manager"]
      (.dict [(.text "Symbol" "new_admin_role",.text "Symbol" "root"),
              (.text "Symbol" "previous_admin_role",.text "Symbol" old)])]
#guard change.attempted allowed == observations ""
#guard change.attempted (prior (.text "Symbol" "before")) == observations "before"
#guard (change.run allowed).map (fun (_,s) => (s.cells s.self roleLoc,s.s_ₘroles_managers "manager")) ==
  .ok (some (.text "Symbol" "root"),some "root")
#guard (change.run (prior (.text "Address" "before"))).map Prod.fst == .error .decode
#guard change.attempted (prior (.text "Address" "before")) ==
  (gate setterInput).attempted allowed ++ [.read roleLoc]
#guard change.attempted (pre chief []) == [.read adminLoc]
def pendingLoc := Location.mk 0 "#PendingAdmin" []
def nomination (n : Int) : Val := (R_PendingTransfer.mk "next" n).toVal
def stateAt (seq : Int) (raw : Option Val) : State := {allowed with
  sequence := seq, liveUntil := fun _ => some 4294967295
  cells := fun _ k => if k == pendingLoc then raw else if k == adminLoc then chief else none}
def leave := entry_renounce_admin
def probeObs := (gate .renounce).attempted allowed ++ [.read pendingLoc]
def clearObs : List Observation := [.write pendingLoc none,.write adminLoc none,
  .event [.text "Symbol" "admin_renounced",.text "Address" "chief"] (.dict [])]
#guard leave.attempted (stateAt 10 none) == probeObs ++ clearObs
#guard leave.attempted (stateAt 10 (some (nomination 9))) == probeObs ++ [.read pendingLoc] ++ clearObs
#guard (leave.run (stateAt 10 (some (nomination 9)))).map (fun (_,s) =>
  (s.cells s.self pendingLoc,s.cells s.self adminLoc)) == .ok (none,none)
#guard leave.attempted (stateAt 10 (some (nomination 10))) == probeObs ++ [.read pendingLoc]
#guard (leave.run (stateAt 10 (some (nomination 10)))).map Prod.fst ==
  .error (.contract .err_TransferInProgress)
#guard (leave.run (stateAt 10 (some (nomination 11)))).map Prod.fst ==
  .error (.contract .err_TransferInProgress)
#guard (leave.run (stateAt 4294967295 (some (nomination 4294967294)))).map Prod.fst == .ok ()
#guard (leave.run (stateAt 10 (some (nomination 4294967296)))).map Prod.fst == .error .decode
#guard (leave.run (stateAt 10 (some (.dict [])))).map Prod.fst == .error .decode
#guard leave.attempted (pre chief []) == [.read adminLoc]
def moveAdmin := entry_transfer_admin_role "next"
def active (raw : Option Val) : State := {stateAt 10 raw with maxLive := 30}
def transferObs (n : Int) := (gate (.transfer "next" (CheckedRenounce.word n))).attempted allowed
def sent (n : Int) := Observation.event [.text "Symbol" "admin_transfer_initiated",
  .text "Address" "chief"] (R_Nomination.mk "next" n).toVal
#guard ((moveAdmin 0).run (active none)).map Prod.fst == .error (.contract .err_NoPendingTransfer)
#guard ((moveAdmin 0).run (active (some (.dict [])))).map Prod.fst == .error .decode
#guard ((moveAdmin 0).run (active (some (R_PendingTransfer.mk "other" 20).toVal))).map Prod.fst ==
  .error (.contract .err_InvalidPendingAccount)
#guard (moveAdmin 0).attempted (active (some (nomination 20))) ==
  transferObs 0 ++ [.read pendingLoc,.write pendingLoc none,sent 0]
#guard ((moveAdmin 9).run (active none)).map Prod.fst == .error (.contract .err_InvalidTransferDeadline)
#guard ((moveAdmin 31).run (active none)).map Prod.fst == .error (.contract .err_InvalidTransferDeadline)
#guard (moveAdmin 31).attempted (active none) == transferObs 31
#guard (moveAdmin 10).attempted (active none) ==
  transferObs 10 ++ [.write pendingLoc (some (nomination 10)),.extend pendingLoc 0 0,sent 10]
#guard (moveAdmin 30).attempted (active none) ==
  transferObs 30 ++ [.write pendingLoc (some (nomination 30)),.extend pendingLoc 20 20,sent 30]
#guard (moveAdmin 20).attempted (pre chief []) == [.read adminLoc]
def accept := entry_accept_admin_transfer
def ready (seq deadline : Int) : State :=
  {stateAt seq (some (nomination deadline)) with allowed := ["next"]}
def reads : List Observation := [.read adminLoc,.read pendingLoc]
def acceptedObs : List Observation := reads ++ [
  .auth "contract" "accept_admin_transfer" "next" false [],
  .write pendingLoc none,.write adminLoc (some (.text "Address" "next")),
  .event [.text "Symbol" "admin_transfer_completed",.text "Address" "next"]
    (R_Accepted.mk "chief").toVal]
#guard (accept.run (pre none [])).map Prod.fst == .error (.contract .err_AdminNotSet)
#guard accept.attempted (pre none []) == [.read adminLoc]
#guard (accept.run (active none)).map Prod.fst == .error (.contract .err_NoPendingTransfer)
#guard (accept.run (active (some (.dict [])))).map Prod.fst == .error .decode
#guard (accept.run (active (some (nomination 4294967296)))).map Prod.fst == .error .decode
#guard (accept.run (ready 11 10)).map Prod.fst == .error (.contract .err_TransferExpired)
#guard accept.attempted (ready 11 10) == reads
#guard (accept.run (active (some (nomination 10)))).map Prod.fst == .error .unauthorized
#guard accept.attempted (active (some (nomination 10))) == reads
#guard accept.attempted (ready 9 10) == acceptedObs
#guard accept.attempted (ready 10 10) == acceptedObs
#guard accept.attempted (ready 4294967295 4294967295) == acceptedObs
#guard (accept.run (ready 10 10)).map (fun (_,s) =>
  (s.cells s.self pendingLoc,s.cells s.self adminLoc,s.s_ₘroles_chief)) ==
    .ok (none,some (.text "Address" "next"),some "next")
def rankLoc (a r : String) := Location.mk 1 "HasRole" [.text "Address" a,.text "Symbol" r]
def memberLoc (n : Int) := Location.mk 1 "RoleAccounts" [(R_RoleAccountKey.mk "manager" n).toVal]
def sizeLoc := Location.mk 1 "RoleAccountsCount" [.text "Symbol" "manager"]
def groupsLoc := Location.mk 1 "#ExistingRoles" []
def roleList (xs : List String) := Val.vector (xs.map (.text "Symbol" ·))
def team (count : Int) (delegated : Bool) : State := {
  linked := true, allowed := ["chief","A"], liveUntil := fun _ => some 2000000
  cells := fun _ k =>
    if k == adminLoc && !delegated then chief
    else if k == roleLoc && delegated then some (.text "Symbol" "root")
    else if k == rankLoc "chief" "root" && delegated then some (.number "u32" 0)
    else if k == rankLoc "A" "manager" then some (.number "u32" 0)
    else if k == memberLoc 0 then some (.text "Address" "A")
    else if k == memberLoc 1 && count == 2 then some (.text "Address" "B")
    else if k == sizeLoc then some (.number "u32" count)
    else if k == groupsLoc then some (roleList ["first","manager","last"])
    else none }
def revoke := entry_revoke_role "A" "manager" "chief"
def quit := entry_renounce_role "manager" "A"
def moved (s : State) := (s.cells s.self (memberLoc 0),s.cells s.self (memberLoc 1),
  s.cells s.self (rankLoc "A" "manager"),s.cells s.self (rankLoc "B" "manager"),s.cells s.self sizeLoc)
#guard (revoke.run (team 2 true)).map (moved ·.2) ==
  .ok (some (.text "Address" "B"),none,none,some (.number "u32" 0),some (.number "u32" 1))
#guard !(revoke.attempted (team 2 true)).contains (.read adminLoc)
#guard (revoke.attempted (team 2 false)).contains (.read adminLoc)
#guard (revoke.run (team 0 true)).map Prod.fst == .error (.contract .err_RoleIsEmpty)
#guard (revoke.run (team 3 true)).map Prod.fst == .error .trap
#guard ((entry_revoke_role "A" "manager" "A").run (team 2 false)).map Prod.fst ==
  .error (.contract .err_UnauthorizedRole)
#guard (quit.run (pre none ["A"])).map Prod.fst == .error (.contract .err_RoleNotHeld)
#guard (quit.run (team 1 false)).map (fun (_,s) => s.cells s.self groupsLoc) ==
  .ok (some (roleList ["first","last"]))
#guard (quit.attempted (team 1 false)).getLast? == some (.event
  [.text "Symbol" "role_revoked",.text "Symbol" "manager",.text "Address" "A"]
  (R_RoleChange.mk "A").toVal)
#guard !(quit.attempted (team 1 false)).contains (.read (memberLoc 0))
#guard !(quit.attempted (team 2 false)).contains (.read groupsLoc)
def addB := entry_grant_role "B" "manager" "chief"
def duplicate := entry_grant_role "A" "manager" "chief"
#guard !(duplicate.attempted (team 1 true)).contains (.read sizeLoc)
#guard !(addB.attempted (team 1 true)).contains (.read groupsLoc)
#guard (addB.run (team 1 true)).map (moved ·.2) ==
  .ok (some (.text "Address" "A"),some (.text "Address" "B"),some (.number "u32" 0),
    some (.number "u32" 1),some (.number "u32" 2))
#guard (addB.attempted (team 1 false)).getLast? == some (.event
  [.text "Symbol" "role_granted",.text "Symbol" "manager",.text "Address" "B"]
  (R_RoleChange.mk "chief").toVal)
def many (n : Nat) : State := {team 0 true with
  cells := fun id k =>
    if k == groupsLoc then some (roleList (List.replicate n "other"))
    else (team 0 true).cells id k}
#guard (addB.run (many 255)).map (fun (_,s) => s.cells s.self groupsLoc) ==
  .ok (some (roleList (List.replicate 255 "other" ++ ["manager"])))
#guard (addB.run (many 256)).map Prod.fst == .error (.contract .err_MaxRolesExceeded)
#guard (addB.run (team 4294967295 true)).map Prod.fst == .error .arithmetic
#guard (addB.attempted (team 4294967295 true)).getLast? ==
  some (.write (rankLoc "B" "manager") (some (.number "u32" 4294967295)))
end OnlyAdmin
"""
            proof = proof.replace("end OnlyAdmin", auth_cases)
            self.assertEqual(proof.count("end MemberView"), 1)
            check(proof.replace("end MemberView", """
def action := eval source entry "manager" 7
def loc := Location.mk 1 "RoleAccounts" [(recordKey ⟨"manager",7⟩).toVal]
def pre (raw : Option Val) (ttl : Option Int) : State := {
  linked := true, cells := fun _ k => if k == loc then raw else none, liveUntil := fun _ => ttl }
def hit := pre (some (.text "Address" "A")) (some 10)
#guard (action.run (pre none none)).map Prod.fst == .error (.contract .err_IndexOutOfBounds)
#guard action.attempted (pre none none) == [.read loc]
#guard (action.run (pre (some (.text "Symbol" "A")) none)).map Prod.fst == .error .decode
#guard (action.run hit).map (fun (a,s) => (a,s.liveUntil loc)) == .ok ("A",some 1555200)
#guard action.attempted hit == [.read loc,.extend loc 1537920 1555200]
#guard (action.run (pre (some (.text "Address" "A")) none)).map Prod.fst == .error .host
end MemberView
"""))
            entry = subprocess.check_output([soro, "emit-lean", source, "--checked-export",
                                             "get_admin"], text=True)
            self.assertEqual(proof.count(entry), 1)
            check(proof.replace(entry, entry.replace("#Admin", "#Other")), "entry = reviewed")

            # Replace only the absent result (void -> false), leaving the
            # export index, imports, sibling functions and metadata intact.
            end = bytes([66, 205, 0, 82, 4, 64, 0, 11, 32, 0, 5, 66, 2, 11, 11])
            self.assertEqual(data.count(end), 1)
            changed = data.replace(end, end[:-3] + bytes([0, 11, 11]))
            self.assertEqual(views.metadata(changed), views.metadata(data))
            altered = views.admin(soro, source, changed, interface)
            check(altered.split("theorem image")[0] + """
example : leaf.isSome = true := by decide +kernel
example : leaf.any (matchesLeaf links key 2) = false := by decide +kernel
end AdminView
""")
            # A rank of zero is encoded as 4, not the missing value 2.
            # Check the source key independently of both vector layouts.
            rank = subprocess.check_output([soro, "emit-lean", source, "--checked-export",
                                            "has_role"], text=True)
            self.assertEqual(proof.count(rank), 1)
            wrong = rank.replace('["account","role"],1537920', '["role","account"],1537920')
            self.assertNotEqual(rank, wrong)
            check(f"""import CheckedRank
example : {wrong} ≠ CheckedRank.reviewed := by decide +kernel
example : CheckedRank.encode (some 0) = 4 := by decide +kernel
example : CheckedRank.checked (m := Option) none none = some none := rfl
example : CheckedRank.checked (m := Option) none (some (-1)) = none := rfl
example : CheckedRank.checked (m := Option) none (some (2^32)) = none := rfl
""")

            def reject_image(original, needle, pos, new, decoded, image="RankImage", args="", mode="",
                             suffix="", module=None, decoder="decode", predicate="accepts"):
                self.assertEqual(original.count(needle), 1)
                damaged = bytearray(original)
                offset = original.index(needle) + pos
                if isinstance(new, bytes):
                    self.assertNotEqual(damaged[offset:offset + len(new)], new)
                    damaged[offset:offset + len(new)] = new
                else:
                    self.assertNotEqual(damaged[offset], new)
                    damaged[offset] = new
                spec = views.metadata(original)
                self.assertEqual(views.metadata(damaged), spec)
                check(f"""import {module or image}
set_option maxRecDepth 65536
set_option maxHeartbeats 30000000
def candidate := {image}.{decoder} {args} {list(damaged)} {list(spec)} {suffix}
example : candidate.isSome = {decoded} := by decide +kernel
example : candidate.any ({image}.{predicate} {mode}) = false := by decide +kernel
""")

            auditor = Path("examples/openzeppelin/confidential/auditor.soro")
            auditor_file = root / "auditor.wasm"
            subprocess.run([soro, "build", auditor, "--protocol", "30", "--out", auditor_file], check=True)
            # Pin the five comparison windows in the private validation body.
            # These checks do not confer coverage on either public update.
            auditor_bytes = auditor_file.read_bytes()
            first_slice = bytes([32, 0, 66, 4, 66, 132, 128, 128, 128, 128, 4, 16, 0])
            for pos, new in [(10, 5), (34, 1), (44, 170), (86, 1), (116, 81), (162, 2),
                             (206, 83), (216, 84), (252, 84), (279, 6), (293, 5), (322, 82)]:
                reject_image(auditor_bytes, first_slice, pos, new, "true", "PointSource", "0")
            for pos in (426, 592):
                reject_image(auditor_bytes, first_slice, pos, 29, "false", "PointSource", "0")
            for rot, edits in [
                ("false", [(368, 81), (390, 28), (400, 33), (407, 167), (412, 132),
                           (424, 2), (438, 0), (442, 8), (460, 1), (466, 143), (477, 14)]),
                ("true", [(530, 28), (555, 8), (567, 81), (576, 132), (590, 2), (604, 0),
                          (606, 2), (631, 1), (637, 143), (647, 1), (661, 5), (663, 15)]),
            ]:
                for pos, new in edits:
                    reject_image(auditor_bytes, first_slice, pos, new, "true",
                                 "KeyUpdate", f"{rot} 5 0", rot)
                label = b"auditor_rotated" if rot == "true" else b"auditor_registered"
                reject_image(auditor_bytes, label, 0, ord("z"), "false",
                             "KeyUpdate", f"{rot} 5 0", rot)
            for fn, rotate in [("register_key", "false"), ("rotate_key", "true")]:
                projection = subprocess.check_output(
                    [soro, "emit-lean", auditor, "--checked-export", fn], text=True)
                for old, new in [("17u256", "18u256"), ("@bn_fr_sub", "@bn_fr_mul"), ("&&", "||"),
                                 ("'manager'", "'admin'"), ('"Key"', '"Other"'), ("3300", "3301"),
                                 ('"old_point"', '"prior"'), ('"write","entries"', '"delete","entries"')]:
                    wrong = projection.replace(old, new)
                    self.assertNotEqual(wrong, projection)
                    check(f"""import PointSource
example : {wrong} ≠ PointSource.reviewed {rotate} 0 := by decide +kernel
""")
            check(f"""import Lean
import WideCompare
import ExportSlice
open WideCompare WasmExecution
set_option maxRecDepth 65536
set_option maxHeartbeats 15000000
def windows : Option Bool := do
  let d ← ExportSlice.directory {list(views.metadata(auditor_bytes))} {list(auditor_bytes)}
  let leaf ← d.lookup d.imports.length
  let sites : List (Nat × Test × Nat) :=
    [(24,.ne,6),(47,.ne,8),(75,.lt,10),(96,.lt,12),(134,.eq,14)]
  return d.imports[3]? == some cmp && sites.all fun (offset,test,j) =>
    ((leaf.code.2.drop offset).take 18 == ops test j 3)
example : windows = some true := by decide +kernel
example : Ordered 1 2 (2^64-1) := by unfold Ordered; decide +kernel
example : reply .lt (2^64-1) = 1 := by decide +kernel
example : result .lt (2^64-1) 0 = 0 := by decide +kernel
example : reply .lt 0 = 0 := by decide +kernel
example : reply .lt 1 = 0 := by decide +kernel
#eval show Lean.CoreM Unit from do
  for ax in ← Lean.collectAxioms ``WideCompare.composed do
    unless #[``propext, ``Quot.sound, ``Classical.choice].contains ax do
      throwError "unexpected axiom {{ax}}"
""")
            key_read = bytes([16, 61, 34, 1, 66, 1, 16, 8])
            for pos, new in [(-13, 5), (-6, 143), (5, 2), (16, 8), (20, 16), (27, 9), (28, 81),
                             (41, 192), (51, 143), (58, 60), (67, 177), (76, 161), (80, 16), (83, 1)]:
                reject_image(auditor_file.read_bytes(), key_read, pos, new, "true", "FixedRead")
            getter = subprocess.check_output(
                [soro, "emit-lean", auditor, "--checked-export", "get_key"], text=True)
            for old, new in [("Bytes64", "Bytes32"), ("501120", "501121"), ("3301", "3300")]:
                altered = getter.replace(old, new)
                self.assertNotEqual(getter, altered)
                check(f"""import FixedRead
example : {altered} ≠ FixedRead.reviewed := by decide +kernel
""")

            missing = bytes([66, 131, 128, 128, 128, 224, 49, 16, 1, 0, 11, 33, 3])
            for pos, new, decoded in [
                (-33, 0, "false"), (-10, 204, "true"), (5, 240, "true"),
                (32, 0, "true"), (41, 177, "true"), (57, 0, "true"),
            ]:
                reject_image(data, missing, pos, new, decoded, "RenewRequired")
            controller = subprocess.check_output(
                [soro, "emit-lean", source, "--checked-export", "get_compliance_address"], text=True)
            altered = controller.replace("501120", "501121")
            self.assertNotEqual(controller, altered)
            check(f"""import RenewRequired
example : {altered} ≠ RenewRequired.reviewed "controllers" := by decide +kernel
""")
            gate = bytes([16, 63, 34, 3, 66, 2, 82, 69])
            for pos, value in [(1, 62), (6, 81), (36, 1), (57, 0), (59, 2), (61, 2)]:
                reject_image(data, gate, pos, value, "true", "ControllerWrite", "none")
            country = Path("examples/openzeppelin/rwa/compliance_country_allow.soro")
            country_file = root / "country.wasm"
            subprocess.run([soro, "build", country, "--protocol", "30", "--out", country_file], check=True)
            country_bytes = country_file.read_bytes()
            binder = Path("examples/openzeppelin/rwa/compliance.soro")
            binder_file = root / "binder.wasm"
            subprocess.run([soro, "build", binder, "--protocol", "30", "--out", binder_file], check=True)
            for src, data_, args, order, needle, pos in [
                (binder, binder_file.read_bytes(), "24 25 26", "(some (true,16))",
                 bytes([16, 40, 26, 32, 0, 16, 4]), 1),
                (country, country_bytes, "28 29 30", "(some (false,12))",
                 bytes([16, 52, 26, 16, 36, 26, 66]), 4),
            ]:
                reject_image(data_, needle, pos, needle[pos] + 1, "true", "ManagerSeeds", args,
                             suffix=order)
                reject_image(data_, bytes([4, 0, 66, 2, 11]), 3, 3, "true", "ManagerSeeds", args,
                             suffix=order)
                projection = subprocess.check_output(
                    [soro, "emit-lean", src, "--checked-export", "__constructor"], text=True)
                altered = projection.replace('___constructor",[],[])', '___constructor",[],[("stmt","do","",0)])')
                self.assertNotEqual(projection, altered)
                check(f"""import ManagerSeeds
example : {altered} ≠ ManagerSeeds.reviewed {args} {order} := by decide +kernel
""")
            reject_image(country_bytes, bytes([16, 57, 34, 3, 66, 2, 82, 69]), 43, 38,
                         "true", "ControllerWrite", "(some 13)")
            reject_image(country_bytes, bytes([16, 6, 32, 0, 16, 79, 32, 1, 66, 1, 16, 7, 26, 66, 2]),
                         7, 0, "true", "ControllerWrite", "(some 13)")
            writer = subprocess.check_output(
                [soro, "emit-lean", country, "--checked-export", "set_compliance_address"], text=True)
            for old in ['"auth"', '"$countries_controllers"']:
                altered = writer.replace(old, '"other"')
                self.assertNotEqual(writer, altered)
                check(f"""import ControllerWrite
example : {altered} ≠ ControllerWrite.reviewed (some 13) := by decide +kernel
""")
            for module, gate, index in [("max_balance", 57, 22), ("initial_lockup_period", 57, 24),
                                        ("supply_limit", 47, 14)]:
                preset = Path(f"examples/openzeppelin/rwa/compliance_{module}.soro")
                preset_file = root / f"preset-{module}.wasm"
                subprocess.run([soro, "build", preset, "--protocol", "30", "--out", preset_file], check=True)
                preset_bytes = preset_file.read_bytes()
                if module == "initial_lockup_period":
                    expiry = bytes.fromhex("10 13 58 04 7e 20 00 20 01 20 02 10 29")
                    for pos, change in [(-31, 0), (-25, 224), (-18, 208), (-15, 4), (-13, 14),
                                        (-8, 5), (-7, 81), (-1, 0), (1, 18), (2, 87), (6, 1),
                                        (8, 0), (10, 0), (12, 46), (15, 1)]:
                        reject_image(preset_bytes, expiry, pos, change, "true", "LockExpiry", "13")
                    projection = subprocess.check_output(
                        [soro, "emit-lean", preset, "--checked-export", "get_locked_amount"], text=True)
                    for old, new in [("@get_locked_details", "@other"), (".total_locked", ".locks"),
                                     ('"checked","-"', '"checked","+"'), ("@fold", "@other"),
                                     ("0i128", "1i128"), ("<=", "<"), ("ledger_sequence", "other"),
                                     ("@sum", "@other"), (".release_ledger", ".amount")]:
                        wrong = projection.replace(old, new, 1)
                        self.assertNotEqual(wrong, projection)
                        check(f"""import LockExpiry
set_option synthInstance.maxSize 512
example : {wrong} ≠ LockExpiry.reviewed 13 := by decide +kernel
""")
                    loop = bytes.fromhex("20 02 21 04 42 0b 21 05 20 04 10 11")
                    for pos, change in [(-50, 0), (-48, 58), (-45, 1), (-43, 38), (-33, 160),
                                        (-26, 0), (-24, 18), (-17, 193), (-15, 87), (-6, 224),
                                        (77, 8), (83, 224), (95, 1), (97, 0), (99, 85), (107, 160),
                                        (119, 5), (123, 143), (130, 3), (134, 0), (136, 5), (145, 193),
                                        (159, 1), (163, 0), (173, 160), (185, 5), (189, 11), (192, 1)]:
                        reject_image(preset_bytes, loop, pos, change, "true", "LockPreset", "24 8")
                    reject_image(preset_bytes, b"lockup_state_preset", 0, 88, "false", "LockPreset", "24 8")
                    for pos, change in [(1, 1), (5, 13), (11, 18), (15, 5), (25, 6), (26, 88), (28, 0),
                                        (30, 4), (32, 5), (34, 7), (36, 17), (44, 203), (52, 7), (54, 5),
                                        (56, 46), (58, 6), (66, 17), (67, 125), (69, 7), (71, 1), (75, 6)]:
                        reject_image(preset_bytes, loop, pos, change, "true", "LockFold")
                    callback = bytes.fromhex("20 01 42 8e f2 b3 9d ad b6 02 10 0d 22 03")
                    for pos, change in [(1, 0), (3, 143), (11, 14), (21, 13), (26, 196), (35, 0),
                                        (49, 87), (56, 13), (59, 87), (69, 240), (76, 0), (78, 254),
                                        (89, 126), (91, 14), (93, 1), (95, 87), (114, 88), (121, 13),
                                        (124, 88), (134, 224), (141, 1), (145, 0), (149, 32), (151, 87)]:
                        reject_image(preset_bytes, callback, pos, change, "true", "LockSum", "8")
                    projection = subprocess.check_output(
                        [soro, "emit-lean", preset, "--checked-export", "preset_locks"], text=True)
                    for old, new in [('"sum","i128"', '"other","i128"'), (".amount", ".release_ledger"),
                                     ("390", "391"), ("391", "392"), ("512", "513"), ("@fold", "@other"),
                                     ('"checked","-"', '"checked","+"'), ('"checked","+"', '"checked","-"'),
                                     ("105727i128", "105726i128"), (">=", ">")]:
                        wrong = projection.replace(old, new, 1)
                        self.assertNotEqual(wrong, projection)
                        check(f"""import LockSum
set_option synthInstance.maxSize 512
example : {wrong} ≠ LockSum.reviewed 24 8 := by decide +kernel
""")
                    check(f"""import LockMath
set_option maxRecDepth 65536
set_option maxHeartbeats 30000000
example : (LockMath.decode {list(preset_bytes)} {list(views.metadata(preset_bytes))}).any
  LockMath.accepts = true := by decide +kernel
""")
                    minus = bytes.fromhex("02 40 20 00 42 ff 01 83 42 0b 52 0d 00")
                    for pos, change in [(20, 13), (23, 1), (27, 7), (28, 136), (35, 136), (41, 2),
                                        (46, 9), (50, 136), (55, 1), (59, 7), (63, 131), (64, 26)]:
                        reject_image(preset_bytes, minus, pos, change, "true", "LockMath")
                    for pos, change in [(3, 1), (9, 13), (10, 81), (12, 1), (42, 124), (53, 81),
                                        (62, 13), (67, 1), (69, 88), (71, 0), (73, 88), (75, 16), (77, 87)]:
                        reject_image(preset_bytes, minus, pos, change, "true", "LockMath")
                    details = bytes.fromhex("10 08 42 84 80 80 80 b0 04 42 84 80 80 80 c0 01 10 03 "
                                            "42 0b 10 09 42 8e f0 b0 94 9d 06 10 0a 10 09 0b")
                    for pos, change in [(1, 10), (7, 160), (14, 208), (17, 4), (19, 12), (21, 8),
                                        (23, 143), (30, 8), (32, 8), (54, 0), (72, 224), (84, 1),
                                        (86, 0), (88, 85), (92, 0), (94, 6), (117, 0), (119, 85),
                                        (128, 177), (137, 161), (141, 6), (161, 1), (165, 85),
                                        (171, 6), (176, 2), (180, 5), (188, 203), (196, 3), (199, 36)]:
                        reject_image(preset_bytes, details, pos, change, "true", "LockDetails", "4")
                    for pos in (0, 12):
                        reject_image(preset_bytes, b"total_lockedLockedDetails", pos, 88,
                                     "true", "LockDetails", "4")
                    projection = subprocess.check_output(
                        [soro, "emit-lean", preset, "--checked-export", "get_locked_details"], text=True)
                    for old, new in [("#schedules", "#other"), ("501120", "501121"), ("518400", "518401"),
                                     ("@empty_details", "@other"), ("0i128", "1i128"), ("@empty_vec", "@other"),
                                     ("total_locked", "other"), ("release_ledger", "other"), ("amount", "other")]:
                        wrong = projection.replace(old, new, 1)
                        self.assertNotEqual(wrong, projection)
                        check(f"""import LockDetails
example : {wrong} ≠ LockDetails.reviewed 4 := by decide +kernel
""")
                    setter = bytes.fromhex("20 02 10 39 1a 42 84 80 80 80 f0 00")
                    for pos, change in [(1, 0), (3, 58), (17, 208), (20, 4), (22, 2), (24, 86),
                                        (26, 0), (28, 0), (30, 5), (33, 11), (46, 160), (49, 4),
                                        (51, 10), (53, 2), (55, 10), (57, 9), (59, 143), (67, 0),
                                        (69, 8), (71, 11), (74, 1)]:
                        reject_image(preset_bytes, setter, pos, change, "true", "PeriodWrite", "24")
                    for literal in (b"LockupPeriod", b"lockup_period_set"):
                        reject_image(preset_bytes, literal, 0, 88, "false", "PeriodWrite", "24")
                    projection = subprocess.check_output(
                        [soro, "emit-lean", preset, "--checked-export", "set_lockup_period"], text=True)
                    for old, new in [("@authorize", "@other"), ("manager", "other"), ("2000", "2001"),
                                     ("periods", "other"), ("lockup_period_set", "other"),
                                     ("@LockupPeriodSet", "@Other"), ('"period","u32"', '"period","i128"')]:
                        wrong = projection.replace(old, new, 1)
                        self.assertNotEqual(wrong, projection)
                        check(f"""import PeriodWrite
example : {wrong} ≠ PeriodWrite.reviewed 24 := by decide +kernel
""")
                    period = bytes.fromhex("42 84 80 80 80 f0 00 42 84 80 80 80 c0 01 10 03 20 00 10 55 22 01")
                    for pos, change in [(5, 224), (12, 208), (19, 86), (23, 0), (25, 6),
                                        (34, 224), (46, 1), (48, 86), (50, 0), (57, 177),
                                        (66, 161), (70, 5), (78, 224), (92, 86), (98, 6),
                                        (103, 1), (105, 0), (107, 5), (112, 5), (113, 113), (122, 5)]:
                        reject_image(preset_bytes, period, pos, change,
                                     "false" if pos == 19 else "true", "PeriodRead")
                    projection = subprocess.check_output(
                        [soro, "emit-lean", preset, "--checked-export", "get_lockup_period"], text=True)
                    for old, new in [("LockupPeriod", "Other"), ("#periods", "#other"),
                                     ("@present", "@absent"), ("501120", "501121"), ("518400", "518401"),
                                     ('"0","u32"', '"1","u32"'), ("Option<u32>", "Option<i128>")]:
                        wrong = projection.replace(old, new, 1)
                        self.assertNotEqual(wrong, projection)
                        check(f"""import PeriodRead
example : {wrong} ≠ PeriodRead.reviewed := by decide +kernel
""")
                if module == "max_balance":
                    caller = bytes.fromhex("20 04 20 02 10 27 22 06")
                    for pos, change in [(1, 3), (3, 4), (5, 40), (13, 160), (27, 0), (29, 143),
                                        (38, 15), (46, 204), (58, 21), (66, 204), (78, 9),
                                        (84, 160), (98, 1), (100, 143), (109, 15), (117, 204),
                                        (129, 20), (137, 2), (138, 82), (142, 1), (151, 204),
                                        (165, 81), (174, 82), (183, 9), (185, 7), (187, 51),
                                        (192, 10), (194, 9), (197, 81), (201, 3), (203, 9),
                                        (205, 14), (207, 3), (209, 2), (211, 52), (215, 1)]:
                        reject_image(preset_bytes, caller, pos, change, "true", "BalanceCaller", "4 17 16")
                    move = bytes.fromhex("20 00 20 01 20 03 10 32")
                    for pos, change in [(1, 2), (3, 2), (5, 4), (7, 49), (10, 3), (16, 16),
                                        (53, 9), (63, 15), (76, 1), (116, 9), (126, 15), (147, 16),
                                        (161, 1), (197, 9), (207, 15), (220, 0), (258, 9), (268, 15),
                                        (281, 0), (291, 1), (293, 1), (295, 4), (297, 10), (299, 50)]:
                        reject_image(preset_bytes, move, pos, change, "true", "BalanceMove", "16 14 15")
                    recovered = bytes.fromhex("20 00 42 84 80 80 80 90 0b")
                    for pos, change in [(1, 1), (7, 160), (14, 144), (21, 0), (25, 21),
                                        (31, 1), (32, 81), (42, 204), (55, 1), (61, 160),
                                        (78, 81), (87, 82), (93, 1), (96, 0), (101, 21), (109, 204)]:
                        reject_image(preset_bytes, recovered, pos, change, "true", "BalanceRecovery", "17")
                    for literal in (b"get_recovered_to", b"stored_identity"):
                        reject_image(preset_bytes, literal, 0, 88, "false", "BalanceRecovery", "17")
                    projection = subprocess.check_output(
                        [soro, "emit-lean", preset, "--checked-export", "on_transfer"], text=True)
                    for old, new in [('"attempt"', '"external"'), ("@recovered", "@other"),
                                     ("get_recovered_to", "stored_identity"), ("@is_some", "@is_none"),
                                     ('"account","Address",0', '"irs","Address",0'), ("!=", "=="),
                                     ("@debit", "@credit"), ("@credit", "@debit"),
                                     ('"false","bool"', '"true","bool"'), ("Recovery", "Forced")]:
                        wrong = projection.replace(old, new, 1)
                        self.assertNotEqual(wrong, projection)
                        check(f"""import BalanceTransfer
example : {wrong} ≠ BalanceTransfer.reviewed 4 17 16 := by decide +kernel
""")
                    credit = bytes.fromhex("20 00 20 01 10 29 21 04")
                    for pos, change in [(1, 1), (3, 0), (5, 40), (9, 3), (11, 254), (22, 126),
                                        (28, 2), (32, 19), (34, 87), (53, 88), (63, 88), (73, 224),
                                        (80, 2), (84, 4), (88, 18), (90, 87), (94, 2), (99, 0),
                                        (102, 4), (104, 1), (106, 41), (125, 88), (135, 88),
                                        (147, 160), (154, 143), (164, 1), (166, 0), (168, 85),
                                        (170, 4), (172, 0)]:
                        reject_image(preset_bytes, credit, pos, change, "true", "BalanceMath", "14",
                                     module="BalanceCredit", decoder="creditImage", predicate="validCredit")
                    created = bytes.fromhex("21 06 20 02 20 06 20 01 42 00 10 31")
                    for pos, change in [(1, 1), (3, 2), (5, 41), (18, 224), (25, 2), (27, 143),
                                        (44, 203), (56, 21), (64, 203), (76, 0), (78, 2),
                                        (80, 0), (82, 1), (84, 50), (87, 1)]:
                        reject_image(preset_bytes, created, pos - 73, change,
                                     "true", "BalanceEntry", "true 4 14", "true")
                    projection = subprocess.check_output(
                        [soro, "emit-lean", preset, "--checked-export", "on_created"], text=True)
                    for old, new in [("@credit", "@debit"), ('"false"', '"true"'), ("@get_id_balance", "@other"),
                                     ("391", "392"), ("393", "394"), ("727i128", "726i128"), ("||", "&&"),
                                     ("@get_max_balance", "@other"), ("holdings", "other"),
                                     ('"checked","+"', '"checked","-"')]:
                        wrong = projection.replace(old, new, 1)
                        self.assertNotEqual(wrong, projection)
                        check(f"""import BalanceHook
example : {wrong} ≠ BalanceHook.reviewed true 4 14 := by decide +kernel
""")
                    debit = bytes.fromhex("20 00 20 01 10 29 21 03")
                    wide = bytes.fromhex("20 01 10 1c 22 02 42 3f 87")
                    narrow = bytes.fromhex("20 01 10 1f 21 02 20 01 10 20")
                    for needle, edits in [
                        (debit, [(1, 1), (3, 0), (5, 40), (9, 3), (11, 2), (30, 88), (37, 5),
                                 (40, 88), (50, 144), (57, 143), (67, 1), (69, 0), (71, 85),
                                 (73, 2), (75, 88), (77, 3), (79, 88), (81, 19), (83, 87), (85, 0)]),
                        (wide, [(3, 29), (7, 62)]),
                        (narrow, [(3, 34), (9, 33)]),
                    ]:
                        for pos, change in edits:
                            reject_image(preset_bytes, needle, pos, change, "true", "BalanceMath", "15",
                                         decoder="debitImage", predicate="validDebit")
                    destroyed = bytes.fromhex("21 06 20 02 20 06 20 01 10 32")
                    for pos, change in [(1, 1), (3, 2), (5, 41), (18, 224), (25, 2), (27, 143),
                                        (44, 203), (56, 21), (64, 203), (76, 0), (78, 2),
                                        (80, 0), (82, 49), (85, 1)]:
                        reject_image(preset_bytes, destroyed, pos - 73, change,
                                     "true", "BalanceEntry", "false 4 15", "false")
                    reject_image(preset_bytes, b"stored_identity", 0, ord("X"),
                                 "false", "BalanceEntry", "false 4 15", "false")
                    projection = subprocess.check_output(
                        [soro, "emit-lean", preset, "--checked-export", "on_destroyed"], text=True)
                    for old, new in [("Registry.stored_identity", "Registry.other"), (".address", ".other"),
                                     ("@debit", "@credit"), ("@get_id_balance", "@other"), ("<=", "<"),
                                     ("392", "391"), ("holdings", "other"), ('"checked","-"', '"checked","+"')]:
                        wrong = projection.replace(old, new, 1)
                        self.assertNotEqual(wrong, projection)
                        check(f"""import BalanceHook
example : {wrong} ≠ BalanceHook.reviewed false 4 15 := by decide +kernel
""")
                    registry = bytes.fromhex("20 00 10 25 10 02 1a 20 01 22 02")
                    for pos, change in [(1, 1), (3, 40), (5, 1), (8, 0), (22, 90), (29, 5),
                                        (32, 90), (42, 240), (49, 143), (58, 1), (60, 86),
                                        (64, 0), (73, 0), (83, 203), (98, 208), (107, 143),
                                        (116, 1), (118, 86), (120, 0), (127, 177)]:
                        reject_image(preset_bytes, registry, pos, change, "true", "BalanceRegistry", "4")
                    for fn, create, idx in [("on_created", "true", 14), ("on_destroyed", "false", 15)]:
                        projection = subprocess.check_output(
                            [soro, "emit-lean", preset, "--checked-export", fn], text=True)
                        for old, new in [("@registry", "@other"), ("@get_compliance_address", "@other"),
                                         (">=", ">"), ("#registries", "#other"), ("501120", "501121"),
                                         ("518400", "518401"), ("396", "395"), ("390", "391")]:
                            wrong = projection.replace(old, new, 1)
                            self.assertNotEqual(wrong, projection)
                            check(f"""import BalanceHook
example : {wrong} ≠ BalanceHook.reviewed {create} 4 {idx} := by decide +kernel
""")
                    batch = bytes.fromhex("20 03 10 39 1a 20 01 10 10 20 02 10 10 51")
                    callback = bytes.fromhex("8e e6 aa 98 9d 07 10 0e 22 03")
                    for needle, edits in [
                        (batch, [(1, 0), (3, 56), (6, 2), (10, 1), (13, 82), (22, 192),
                                 (29, 2), (35, 143), (42, 1), (46, 143), (56, 1), (62, 2),
                                 (68, 5), (79, 89), (81, 0), (85, 2), (87, 7), (97, 203),
                                 (105, 7), (107, 5), (109, 44), (111, 4), (119, 32)]),
                        (callback, [(0, 143), (15, 203), (25, 2), (29, 143), (47, 205),
                                    (57, 1), (59, 14), (69, 10), (74, 196), (83, 4),
                                    (85, 46), (88, 1)]),
                    ]:
                        for pos, change in edits:
                            reject_image(preset_bytes, needle, pos, change, "true", "IdBatch", "22 9 11")
                    projection = subprocess.check_output(
                        [soro, "emit-lean", preset, "--checked-export", "batch_preset_id_balances"], text=True)
                    for old, new in [("@authorize", "@other"), ("==", "!="), ("397", "398"),
                                     ("@fold", "@other"), ("@Batch", "@Other"), ("apply_one", "other"),
                                     ("@preset", "@other"), (".token", ".other"), (".balances", ".other"),
                                     ("@get", "@other"), ('"value","index"', '"value","identity"')]:
                        wrong = projection.replace(old, new, 1)
                        self.assertNotEqual(wrong, projection)
                        check(f"""import IdBatch
example : {wrong} ≠ IdBatch.reviewed 11 := by decide +kernel
""")
                    caller = bytes.fromhex("20 03 10 39 1a 20 00 20 01 20 02 10 2c")
                    helper = bytes.fromhex("20 02 22 03 42 c0 00 83 50 04 7f 20 03 42 0b 59")
                    for needle, edits in [
                        (caller, [(1, 0), (3, 56), (6, 1), (8, 0), (10, 3), (12, 43), (15, 0)]),
                        (helper, [(1, 1), (15, 90), (22, 5), (25, 90), (35, 240),
                                  (42, 1), (44, 40), (54, 192), (61, 143), (71, 1), (73, 0),
                                  (75, 85), (77, 1), (79, 0), (97, 160), (104, 1), (108, 0),
                                  (114, 143), (123, 0), (130, 1)]),
                    ]:
                        for pos, change in edits:
                            reject_image(preset_bytes, needle, pos, change, "true", "IdPreset", "22 9")
                    reject_image(preset_bytes, b"id_balance_preset", 0, ord("X"), "false", "IdPreset", "22 9")
                    projection = subprocess.check_output(
                        [soro, "emit-lean", preset, "--checked-export", "preset_id_balance"], text=True)
                    for old, new in [("@authorize", "@other"), ("@preset", "@other"), (">=", ">"),
                                     ("@is_preset_completed", "@other"), ("390", "391"), ("395", "394"),
                                     ("holdings", "other"), ("IdBalancePreset", "Other"),
                                     ('"value","identity"', '"value","token"')]:
                        wrong = projection.replace(old, new, 1)
                        self.assertNotEqual(wrong, projection)
                        check(f"""import IdPreset
example : {wrong} ≠ IdPreset.reviewed 22 9 := by decide +kernel
""")
                    holding = bytes.fromhex("20 00 20 01 10 56 22 02 42 01 10 05")
                    for pos, change in [(-31, 204), (-17, 204), (-9, 143), (1, 1), (3, 0),
                                        (9, 0), (11, 6), (16, 143), (26, 1), (28, 0),
                                        (39, 177), (48, 161), (56, 143), (66, 1), (68, 0),
                                        (70, 85), (81, 2), (83, 0), (95, 12), (100, 198),
                                        (109, 3), (112, 2)]:
                        reject_image(preset_bytes, holding, pos, change, "true", "IdBalance")
                    reject_image(preset_bytes, holding, 5, 85, "false", "IdBalance")
                    projection = subprocess.check_output(
                        [soro, "emit-lean", preset, "--checked-export", "get_id_balance"], text=True)
                    for old, new in [("IdBalance", "Other"), ("#holdings", "#other"),
                                     ('"value","identity"', '"value","token"'),
                                     ("501120", "1"), ("518400", "2"), ("0i128", "1i128")]:
                        wrong = projection.replace(old, new, 1)
                        self.assertNotEqual(wrong, projection)
                        check(f"""import IdBalance
example : {wrong} ≠ IdBalance.reviewed := by decide +kernel
""")
                    args = ("true", "SupplyRead", '"get_max_balance"', '"MaxBalance".toUTF8.toList')
                    reject_image(preset_bytes, b"MaxBalanceModule", 9, ord("X"), *args)
                    tail = bytes.fromhex("42 04 42 84 80 80 80 a0 01 10 03 20 00 10 55 22 02")
                    for pos, change in [(-16, 177), (-7, 161), (7, 176), (12, 1), (14, 84),
                                        (18, 0), (20, 6), (25, 1), (29, 5), (39, 12),
                                        (44, 198), (56, 2)]:
                        reject_image(preset_bytes, tail, pos, change, *args)
                    projection = subprocess.check_output(
                        [soro, "emit-lean", preset, "--checked-export", "get_max_balance"], text=True)
                    for old, new in [("MaxBalance", "SupplyLimit"), ("#limits", "#other"),
                                     ("501120", "1"), ("518400", "2"), ("0i128", "1i128")]:
                        wrong = projection.replace(old, new, 1)
                        self.assertNotEqual(wrong, projection)
                        check(f"""import SupplyRead
example : {wrong} ≠ SupplyRead.reviewed "get_max_balance" "limits" "MaxBalance" := by decide +kernel
""")
                if module in ("max_balance", "supply_limit"):
                    maximum = module == "max_balance"
                    mode = ".balance" if maximum else ".supply"
                    args = ("SupplyWrite", f"{mode} {index}", mode)
                    limit_write = bytes.fromhex(
                        f"20 02 10 {gate:02x} 1a 20 01 22 04 42 c0 00 83 50 04 7f "
                        "20 04 42 0b 59 05 20 04 42 0b 10 08 42 00 59 0b "
                        "45 04 40 42 83 80 80 80 e0 30 10 01 00 0b 42 04")
                    field_end = 100 if maximum else 102
                    for pos, change in [(1, 0), (6, 0), (10, 193), (19, 12), (20, 90),
                                        (25, 12), (27, 5), (30, 90), (40, 240), (58, 2),
                                        (62, 0), (64, 0), (89, 2), (95, 143), (field_end, 0),
                                        (field_end + 7, 0)]:
                        reject_image(preset_bytes, limit_write, pos, change, "true", *args)
                    reject_image(preset_bytes, limit_write, 75, 192, "false", *args)
                    projection = subprocess.check_output(
                        [soro, "emit-lean", preset, "--checked-export", f"set_{module}"], text=True)
                    record = "MaxBalanceSet" if maximum else "SupplyLimitSet"
                    for old, new in [(">=", ">"), ("390", "391"), ("@authorize", "@other"),
                                     (module + "_set", "other"), ("0i128", "1i128"),
                                     (record, "Other"), ("limits", "counts")]:
                        wrong = projection.replace(old, new, 1)
                        self.assertNotEqual(wrong, projection)
                        check(f"""import SupplyWrite
example : {wrong} ≠ SupplyWrite.reviewed {mode} {index} := by decide +kernel
""")
                if module == "supply_limit":
                    for create, suffix, edits in [
                        ("true", "42 ff ff", [(68, 126), (78, 16), (99, 88), (109, 88),
                                              (119, 224), (134, 15), (142, 37), (161, 88),
                                              (171, 88), (181, 176), (192, 39)]),
                        ("false", "20 05", [(76, 88), (86, 88), (96, 144), (105, 1),
                                           (113, 16), (115, 76), (117, 39)]),
                    ]:
                        prefix = bytes.fromhex("20 02 10 25 21 05 20 01 " + suffix)
                        for pos, change in [(3, 38), (5, 1), (51, 36), *edits]:
                            reject_image(preset_bytes, prefix, pos - 48, change, "true",
                                         "SupplyHook", create, create)
                        fn = "on_created" if create == "true" else "on_destroyed"
                        projected = subprocess.check_output(
                            [soro, "emit-lean", preset, "--checked-export", fn], text=True)
                        for old, new in [("@get_compliance_address", "@other"), ("@get_supply_count", "@other"),
                                         ("<=", "<"), ('"checked","-"', '"checked","+"'),
                                         ("@update", "@other"), ("frozen", "other")]:
                            wrong = projected.replace(old, new, 1)
                            self.assertNotEqual(wrong, projected)
                            check(f"""import SupplyHook
example : {wrong} ≠ SupplyHook.reviewed {create} := by decide +kernel
""")
                    for needle, pos, change in [("20 01 10 1a 22 02 42 3f", 3, 27),
                                                ("20 01 10 1a 22 02 42 3f", 7, 62),
                                                ("20 01 10 1d 21 02 20 01", 9, 31),
                                                ("20 01 10 1d 21 02 20 01", 29, 81)]:
                        reject_image(preset_bytes, bytes.fromhex(needle), pos, change, "true",
                                     "SupplyHook", "true", "true")
                    preset_tail = bytes.fromhex("20 00 10 26 50 45 04 40 42 83 80 80 80 b0 31")
                    update = bytes.fromhex("42 84 80 80 80 b0 03 42 84 80 80 80 b0 01 10 03 20 00 10 4b 20 01")
                    for pos, change in [(1, 2), (3, 37), (4, 69), (13, 160),
                                        (20, 2), (22, 0), (24, 42), (27, 0)]:
                        reject_image(preset_bytes, preset_tail, pos, change, "true", "SupplyPreset", "14 7")
                    for pos, change in [(17, 1), (21, 0), (23, 0), (48, 1), (54, 143), (62, 0), (69, 0)]:
                        reject_image(preset_bytes, update, pos, change, "true", "SupplyPreset", "14 7")
                    for pos, change in [(5, 160), (34, 192)]:
                        reject_image(preset_bytes, update, pos, change, "false", "SupplyPreset", "14 7")
                    projected = subprocess.check_output(
                        [soro, "emit-lean", preset, "--checked-export", "preset_supply_count"], text=True)
                    for old, new in [("395", "394"), ("@is_preset_completed", "@other"), ("!", "~"),
                                     ("@update", "@other"), ("counts", "limits"), ("SupplyCount", "Other"),
                                     ("supply_count_updated", "other"), ("@SupplyCountUpdated", "@Other")]:
                        wrong = projected.replace(old, new, 1)
                        self.assertNotEqual(wrong, projected)
                        check(f"""import SupplyPreset
example : {wrong} ≠ SupplyPreset.reviewed 14 7 := by decide +kernel
""")
                    for field, pointer, literal in [
                            ("count", "84 80 80 80 b0 03", b"SupplyCountPresetCompleted"),
                            ("limit", "04", b"SupplyLimitModuleCompliance")]:
                        fn = "get_supply_" + field
                        key = "Supply" + field.title()
                        tail = bytes.fromhex(f"42 {pointer} 42 84 80 80 80 b0 01 10 03 20 00 10 4b 22 02")
                        anchor = len(tail) - 2
                        args = ("true", "SupplyRead", f'"{fn}"', f'"{key}".toUTF8.toList')
                        reject_image(preset_bytes, literal, 0, ord("R"), *args)
                        # Relative to the second probe's local.tee; both literals have
                        # length 11 but their packed pointers use different LEB widths.
                        for pos, change in [(-31, 177), (-22, 161), (-3, 1), (3, 0), (5, 6),
                                            (10, 1), (14, 5), (24, 12), (29, 198), (41, 2)]:
                            offset = pos + anchor - (5 if field == "count" and pos < -20 else 0)
                            reject_image(preset_bytes, tail, offset, change, *args)
                        projection = subprocess.check_output(
                            [soro, "emit-lean", preset, "--checked-export", fn], text=True)
                        for old, new in [(key, "Other"), ("#" + field + "s", "#other"),
                                         ("501120", "1"), ("518400", "2"), ("0i128", "1i128")]:
                            wrong = projection.replace(old, new, 1)
                            self.assertNotEqual(wrong, projection)
                            check(f"""import SupplyRead
example : {wrong} ≠ SupplyRead.reviewed "{fn}" "{field}s" "{key}" := by decide +kernel
""")
                    guards = bytes.fromhex("20 00 42 ff 01 83 42 cc 00 52 04 40 00 0b 20 01 42 ff 01 83 42 cc 00")
                    self.assertEqual(preset_bytes.count(guards), 1)
                    start = preset_bytes.index(guards)
                    for pos, new in [(7, 205), (21, 205), (35, 4), (37, 12), (42, 198),
                                     (45, 71), (57, 204), (71, 203), (79, 0)]:
                        changed = bytearray(preset_bytes)
                        self.assertNotEqual(changed[start + pos], new)
                        changed[start + pos] = new
                        check(f"""import EmptyTransfer
set_option maxRecDepth 65536
def leaf := ExportSlice.read "on_transfer".toUTF8.toList {list(views.metadata(preset_bytes))} {list(changed)}
example : leaf.isSome = true := by decide +kernel
example : leaf.any EmptyTransfer.accepts = false := by decide +kernel
""")
                    empty = subprocess.check_output(
                        [soro, "emit-lean", preset, "--checked-export", "on_transfer"], text=True)
                    for old, new in [("Delegated", "Other"), ("balance", "other"), ("i128", "u128")]:
                        wrong = empty.replace(old, new, 1)
                        self.assertNotEqual(wrong, empty)
                        check(f"""import EmptyTransfer
example : {wrong} ≠ EmptyTransfer.reviewed := by decide +kernel
""")
                mark = bytes([32, 1, 16, gate, 26, 66])
                for pos, new in [(1, 0), (3, gate + 1), (17, 224), (22, 1), (26, 0),
                                 (28, 2), (46, 144), (53, 1), (62, 1)]:
                    reject_image(preset_bytes, mark, pos, new, "true", "PresetMark", str(index))
                for pos in (10, 39):
                    # Bit 4 of the fifth LEB byte is bit 32 of the packed pointer.
                    moved = preset_bytes[preset_bytes.index(mark) + pos] ^ 0x10
                    reject_image(preset_bytes, mark, pos, moved, "false", "PresetMark", str(index))
                checked_mark = subprocess.check_output(
                    [soro, "emit-lean", preset, "--checked-export", "mark_preset_completed"], text=True)
                for old, new in [("PresetCompleted", "Other"), ("'manager'", "'executor'"),
                                 ("'preset_completed'", "'wrong'"), ("@empty_map", "@other")]:
                    wrong = checked_mark.replace(old, new)
                    self.assertNotEqual(wrong, checked_mark)
                    check(f"""import PresetMark
example : {wrong} ≠ PresetMark.reviewed {index} := by decide +kernel
""")
                reject_image(preset_bytes, b"PresetCompleted", 0, ord("R"), "true", "PresetRead")
                branch = bytes([34, 2, 167, 4, 64, 66])
                for pos, new in [(-3, 2), (1, 1), (10, 144), (17, 224), (22, 1),
                                 (26, 2), (33, 177), (42, 161), (50, 0)]:
                    reject_image(preset_bytes, branch, pos, new, "true", "PresetRead")
                checked_preset = subprocess.check_output(
                    [soro, "emit-lean", preset, "--checked-export", "is_preset_completed"], text=True)
                for old, new in [("PresetCompleted", "Other"), ("@present", "@absent"),
                                 ("501120", "501121"), ("518400", "518401")]:
                    wrong = checked_preset.replace(old, new)
                    self.assertNotEqual(wrong, checked_preset)
                    check(f"""import PresetRead
example : {wrong} ≠ PresetRead.reviewed := by decide +kernel
""")
            for module, gate, pair, put in [
                ("country_allow", 2, 79, 7), ("country_restrict", 2, 79, 7),
                ("max_balance", 22, 85, 4), ("time_transfers_limits", 20, 83, 4),
            ]:
                registry = Path(f"examples/openzeppelin/rwa/compliance_{module}.soro")
                binary = root / f"{module}.wasm"
                subprocess.run([soro, "build", registry, "--protocol", "30", "--out", binary], check=True)
                registry_bytes = binary.read_bytes()
                if module.startswith("country"):
                    # Source function 24 is the private relation decoder in both
                    # fixtures. This does not certify either public caller.
                    check(f"""import RelationImage
set_option maxRecDepth 65536
set_option maxHeartbeats 30000000
open RelationCode
def image := decode 24 {list(registry_bytes)} {list(views.metadata(registry_bytes))}
example (x : Nat) : ∃ i, image = some i ∧ RankFrames.Ends (execute i x) ∧
    literals i = true ∧ execute i x = requests i.base x := by
  have ok : image.any accepts = true := by decide +kernel
  cases eq : image with
  | none => simp [eq] at ok
  | some i =>
    rw [eq,Option.any_some] at ok
    exact ⟨i,rfl,finishes ok x,sound ok x⟩
""")
                    start = bytes.fromhex("20 00 22 02 42 04 10 10 22 01")
                    person = bytes.fromhex("20 07 42 84 80 80 80 20 10 10 22 16")
                    org = bytes.fromhex("20 1b 42 84 80 80 80 10 10 10 22 29")
                    for needle, edits in [
                        (start, [(5, 5), (22, 176), (31, 3), (44, 82), (51, 16), (54, 82)]),
                        (person, [(7, 16), (14, 5), (21, 20)]),
                        (org, [(19, 15), (24, 203), (39, 16), (46, 5), (53, 41)]),
                        (b"OperatingJurisdiction", [(0, ord("X"))]),
                    ]:
                        for pos, new in edits:
                            reject_image(registry_bytes, needle, pos, new, "true", "RelationCode",
                                         "24", module="RelationImage")
                    restricted = module == "country_restrict"
                    flag = str(restricted).lower()
                    relation = subprocess.check_output(
                        [soro, "emit-lean", registry, "--checked-export", "on_created"], text=True)
                    for old, new in [
                        ('"match:","u32",6', '"match:","u32",5'),
                        ('"branch","Residence"', '"branch","Citizenship"'),
                        ('"branch","OperatingJurisdiction"', '"branch","TaxJurisdiction"'),
                        ('"value","c","u32"', '"value","label","Symbol"'),
                        ('"Custom",["Symbol","u32"]', '"Custom",["u32","Symbol"]'),
                        ('"Individual",["IndividualCountryRelation"]', '"Individual",["OrganizationCountryRelation"]'),
                        ('"value","person"', '"value","org"'),
                        (f'"value","{flag}","bool"', '"value","other","bool"'),
                        ('"logic","||"', '"logic","&&"'),
                        ('"field",".found"', '"field",".restrict"'),
                        ('"field",".country"', '"field",".metadata"'),
                        ('"@$countries_code"', '"@other"'),
                        ('"@Lookup","Lookup",3', '"@Lookup","Lookup",2'),
                        ('"metadata","Val"', '"metadata","Symbol"'),
                        ('"@fold","Lookup",3', '"@fold","Lookup",2'),
                        ('"call","$countries_lookup"', '"call","other"'),
                        ('"check","CountryRestricted"', '"check","CountryNotAllowed"'),
                        ('"value","false","bool",0),("call","$countries_lookup"',
                         '"value","true","bool",0),("call","$countries_lookup"'),
                    ]:
                        wrong = relation.replace(old, new, 1)
                        self.assertNotEqual(wrong, relation)
                        check(f"""import RegistrySource
example : {wrong} ≠ RegistrySource.reviewed (RelationSource.reviewed {flag} 24 25 (16,17)) 26 := by decide +kernel
""")
                    check(f"""import RelationSource
set_option maxRecDepth 65536
set_option maxHeartbeats 30000000
open RelationCode
def sibling := decode 25 {list(registry_bytes)} {list(views.metadata(registry_bytes))}
example : sibling.isSome = true := by decide +kernel
example : sibling.any accepts = false := by decide +kernel
""")
                    # Decode country first, then short-circuit on found. Both
                    # predicates and the rebuilt accumulator must stay linked.
                    caller = bytes.fromhex("20 03 10 30 21 04 20 00 42 8e d2 b3 9d bd 05")
                    for pos, new in [(1, 0), (3, 39), (7, 1), (9, 143), (20, 2), (32, 0),
                                     (37, 143), (51, 2), (90, 3), (92, 40), (124, 41),
                                     (133, 231), (142, 231), (168, 143), (206, 211), (212, 4)]:
                        reject_image(registry_bytes, caller, pos, new, "true", "LookupFrames",
                                     f"{flag} 24 25 (16,17)", module="LookupImage")
                    loop = bytes.fromhex("21 09 20 08 10 0f 21 0b")
                    for pos, new in [(-3, 1), (3, 7), (9, 5), (20, 88), (22, 0), (24, 8),
                                     (38, 205), (50, 50), (56, 129), (61, 125), (73, 0),
                                     (84, 211), (107, 132), (146, 14), (154, 132)]:
                        reject_image(registry_bytes, loop, pos, new, "true", "RegistryFold",
                                     "26 25", module="RegistryImage")
                    receive = bytes.fromhex("20 00 10 4f 22 03 42 01 10 08 a7 04 7e 20 03 42 01 10 09 "
                                            "22 04 42 ff 01 83 42 cd 00 52 04 40 00 0b 20 04 05 42 "
                                            "83 80 80 80 c0 31")
                    reject_image(registry_bytes, b"get_country_data_entries", 4, ord("x"), "false",
                                 "RegistryReceive", "26")
                    for pos, new in [(1, 1), (3, 80), (7, 2), (9, 9), (16, 2), (18, 8),
                                     (26, 204), (37, 132), (59, 1), (61, 80), (63, 2),
                                     (65, 133), (74, 133), (83, 9), (86, 4), (95, 133),
                                     (106, 0), (110, 17), (118, 204), (128, 8), (130, 7)]:
                        reject_image(registry_bytes, receive, pos, new, "true", "RegistryReceive", "26")
                    created = bytes.fromhex("20 02 20 00 42 8e f0 b8 f5 9d cd 9a 01 10 05 22 04")
                    for pos, new in [(-27, 12), (-7, 204), (1, 0), (3, 1), (5, 143),
                                     (14, 6), (22, 204), (30, 3), (32, int(not restricted)),
                                     (34, 49), (37, 1)]:
                        reject_image(registry_bytes, created, pos, new, "true", "CountryHook",
                                     "false 26", mode=flag)
                    transfer = subprocess.check_output(
                        [soro, "emit-lean", registry, "--checked-export", "on_transfer"], text=True)
                    for old, new in [('"value","to"', '"value","_from"'),
                                     ('"branch","Forced"', '"branch","Standard"'),
                                     ('"logic","!"', '"logic","||"'),
                                     ('"Delegated",["Address"]', '"Delegated",[]'),
                                     ('"@$countries_receive"', '"@other"')]:
                        wrong = transfer.replace(old, new, 1)
                        self.assertNotEqual(wrong, transfer)
                        check(f"""import CountryTransfer
example : {wrong} ≠ CountryTransfer.reviewed {flag} 27 := by decide +kernel
""")
                    wrapper = bytes.fromhex("20 04 20 01 42 8e f0 b8 f5 9d cd 9a 01 10 05 22 06")
                    kinds = bytes.fromhex("20 02 22 05 42 04 10 10 22 04 22 06 42 c0 00 83")
                    for needle, edits in [
                        (wrapper, [(1, 0), (3, 0), (5, 143), (22, 204), (32, 2),
                                   (34, int(not restricted)), (36, 50)]),
                        (kinds, [(1, 1), (5, 5), (22, 143), (44, 16), (67, 1), (107, 16),
                                 (144, 204), (152, 1), (211, 0), (249, 16), (272, 0),
                                 (285, 1), (287, 0), (289, 2), (291, 49)]),
                    ]:
                        for pos, new in edits:
                            reject_image(registry_bytes, needle, pos, new, "true", "CountryTransfer",
                                         "27 26", mode=flag)
                    field = "restricted" if restricted else "allowed"
                    symbol = field.title() + "Country"
                    probe = bytes.fromhex("20 01 a7 41 04 47 04 40 00 0b 42 84 80 80 80 " +
                                          ("d0 05" if restricted else "c0 03"))
                    mode = f'"{symbol}".toUTF8.toList'
                    reject_image(registry_bytes, probe, 31, 79, "false", "CountryRead", flag, mode)
                    for pos, change in [(4, 5), (15, 176), (27, 1), (29, 0),
                                        (35, 2), (37, 9), (48, 176), (62, 0), (64, 79),
                                        (73, 160), (82, 176), (90, 2)]:
                        reject_image(registry_bytes, probe, pos, change, "true", "CountryRead", flag, mode)
                    reject_image(registry_bytes, symbol.encode(), 0, 88, "true", "CountryRead", flag, mode)
                    projected = subprocess.check_output(
                        [soro, "emit-lean", registry, "--checked-export", f"is_country_{field}"], text=True)
                    for old, new in [("u32", "i32"), ("#$countries_", "#other_"), (symbol, "Other"),
                                     ("501120", "501121"), ("518400", "518401"), ("$if", "$else")]:
                        wrong = projected.replace(old, new, 1)
                        self.assertNotEqual(wrong, projected)
                        check(f"""import CountryRead
example : {wrong} ≠ CountryRead.reviewed {flag} := by decide +kernel
""")
                    for add in (True, False):
                        delta = int(not add)
                        op = ("restrict" if restricted else "allow") if add else (
                            "unrestrict" if restricted else "disallow")
                        callback = bytes([32, 0, 32, 1, 16, 40 + int(restricted), 80 if add else 167])
                        loop = bytes.fromhex("20 02 20 04 10 10 22 06 a7 41 04 47 04 40 00 0b 20 06 20 04 10")
                        loop += bytes([44 + delta])
                        store = bytes.fromhex("20 00 20 01 10 50") + (
                            bytes.fromhex("42 02 42 01 10 07") if add else bytes.fromhex("42 01 10 0e"))
                        for batch in (False, True):
                            mode = f"⟨{restricted},{add},{batch}⟩".lower()
                            args = f"{mode} 2 {22+delta} {20+delta} {18+delta}"
                            def reject(needle, pos, new):
                                reject_image(registry_bytes, needle, pos, new, "true", "CountryChange", args, mode)
                            main = bytes.fromhex("20 02 10 1a 1a 20 00") + (
                                bytes.fromhex("20 01") if batch else bytes.fromhex("10 00 20 01 10 01"))
                            main += bytes([16, 46 + delta])
                            reject(main, 1, 0)
                            reject(main, len(main)-1, 47 - delta)
                            if batch:
                                for pos, new in [(3, 3), (10, 5), (17, 4), (21, 45-delta), (31, 17)]:
                                    reject(loop, pos, new)
                                reject(callback, 6, 167 if add else 80)
                                reject(callback, 14, 43-delta)
                                event = store + bytes.fromhex("1a 10 00 42")
                                reject(event, 7, 3)
                                reject(event, len(store)+22, 1)
                            else:
                                reject(main, 10, 0)
                            fn = (f"batch_{op}_countries" if batch else
                                  ("add_" if add else "remove_") +
                                  ("country_restriction" if restricted else "allowed_country"))
                            original = subprocess.check_output(
                                [soro, "emit-lean", registry, "--checked-export", fn], text=True)
                            for old in ["@authorize", "@fold", f"@is_country_{field}", "@CountryChange",
                                        "@vec" if not batch else "Vec<u32>"]:
                                wrong = original.replace(old, "other", 1)
                                self.assertNotEqual(wrong, original)
                                check(f"""import CountryChange
example : {wrong} ≠ CountryChange.reviewed {args} := by decide +kernel
""")
                idx = "(some 15)" if module.startswith("country") else "none"
                args = f"{gate} {idx}"
                store = bytes.fromhex("42 8e fc f7 9c ee e5 aa 3b 20 00 10") + bytes([pair, 32, 1, 66, 1, 16, put])
                for pos, new in [(1, 143), (10, 1), (14, 0), (16, 2)]:
                    reject_image(registry_bytes, store, pos, new, "true", "RegistryWrite", args)
                if idx == "none":
                    reject_image(registry_bytes, store, -4, 0, "true", "RegistryWrite", args)
                else:
                    invoke = bytes([32, 2, 16, 26, 26, 32, 0, 32, 1, 16, 39])
                    for pos, new in [(1, 0), (8, 2), (10, 37)]:
                        reject_image(registry_bytes, invoke, pos, new, "true", "RegistryWrite", args)
                setter = subprocess.check_output(
                    [soro, "emit-lean", registry, "--checked-export", "set_identity_registry_storage"], text=True)
                for old, new in [("Registry", "Other"), ("'manager'", "'executor'"),
                                 ('"value","irs"', '"value","token"')]:
                    wrong = setter.replace(old, new, 1)
                    self.assertNotEqual(wrong, setter)
                    check(f"""import RegistryWrite
example : {wrong} ≠ RegistryWrite.reviewed {args} := by decide +kernel
""")
            wrapper = Path("examples/openzeppelin/sac_admin_wrapper/sac_admin_wrapper.soro")
            asset_file = root / "asset.wasm"
            subprocess.run([soro, "build", wrapper, "--protocol", "30", "--out", asset_file], check=True)
            asset = asset_file.read_bytes()
            seed_call = bytes([16, 29, 26, 16, 0, 66, 142, 208, 166, 15])
            for pos, new in [(-22, 1), (-18, 2), (-12, 143), (1, 30), (6, 143),
                             (13, 1), (15, 1), (17, 7), (20, 1)]:
                reject_image(asset, seed_call, pos, new, "true", "AssetInit", "6 7 8")
            constructor = subprocess.check_output(
                [soro, "emit-lean", wrapper, "--checked-export", "__constructor"], text=True)
            for old, new in [("#Sac", "#Other"), ('"value","sac"', '"value","manager"'),
                             ("'manager'", "'executor'"), ("@empty_vec", "@vec")]:
                wrong = constructor.replace(old, new)
                self.assertNotEqual(wrong, constructor)
                check(f"""import AssetInit
example : {wrong} ≠ AssetInit.reviewed 6 7 8 := by decide +kernel
""")
            admin_gate = bytes([16, 34, 34, 2, 66, 2, 82, 69])
            for pos, new in [(1, 35), (6, 81), (11, 132), (23, 1), (28, 82), (34, 1),
                             (41, 143), (50, 1), (59, 1), (69, 204), (80, 132),
                             (91, 143), (103, 1), (107, 8), (111, 1)]:
                reject_image(asset, admin_gate, pos, new, "true", "AssetAdmin")
            setter = subprocess.check_output(
                [soro, "emit-lean", wrapper, "--checked-export", "set_admin"], text=True)
            for old, new in [("@get_admin", "@other"), ("AdminNotSet", "SACNotSet"),
                             ("@unwrap", "@other"), ('"value","new_admin"', '"value","_operator"'),
                             ("Asset.set_admin", "Other.set_admin")]:
                wrong = setter.replace(old, new)
                self.assertNotEqual(wrong, setter)
                check(f"""import AssetAdmin
example : {wrong} ≠ AssetAdmin.reviewed 1 := by decide +kernel
""")
            for fn, method, label in [
                ("mint", ".mint", "42 8e f2 b3 d7 0c"),
                ("clawback", ".clawback", "42 8e e0 a8 f3 c9 b7 c6 d1 00"),
                ("set_authorized", ".authorize", "42 04 42 84 80 80 80 e0 01 10 08"),
            ]:
                symbol = bytes.fromhex(label)
                needle = symbol + bytes([16, 0, 32, 0, 16, 1, 32, 1, 16, 1, 16, 7])
                for pos, new in [(-56, 0), (-49, 143), (-40, 1), (-31, 1), (-21, 204),
                                 (-10, 132), (1, symbol[1] + 1), (len(symbol) + 3, 2),
                                 (len(symbol) + 7, 0), (len(symbol) + 15, 1)]:
                    reject_image(asset, needle, pos, new, "true", "AssetCall", f"{method} 1", method)
                checked_call = subprocess.check_output(
                    [soro, "emit-lean", wrapper, "--checked-export", fn], text=True)
                for old, new in [("Asset.", "Other."), ("#Sac", "#Other"),
                                 ("@manager_auth", "@other"), ("109", "110")]:
                    wrong = checked_call.replace(old, new)
                    self.assertNotEqual(wrong, checked_call)
                    check(f"""import AssetCall
example : {wrong} ≠ AssetCall.reviewed {method} 1 := by decide +kernel
""")
            hooks = Path("examples/openzeppelin/rwa/compliance_transfer_allow.soro")
            hook_file = root / "hooks.wasm"
            subprocess.run([soro, "build", hooks, "--protocol", "30", "--out", hook_file], check=True)
            hook_bytes = hook_file.read_bytes()
            # The probe and renewal must independently rebuild [AllowedUser, token, user].
            probe = bytes([32, 1, 16, 9, 34, 2, 66, 1, 16, 5, 167, 4, 126])
            renewal = bytes([32, 1, 16, 9, 66, 1, 66, 132, 128, 128, 128, 128, 176, 233, 3])
            for pattern, edits in [
                (probe, [(-3, 1), (1, 0), (7, 2), (10, 80), (16, 0), (18, 28), (21, 1)]),
                (renewal, [(1, 0), (5, 2), (12, 177), (21, 161), (28, 0)]),
            ]:
                for pos, new in edits:
                    reject_image(hook_bytes, pattern, pos, new, "true", "ScopedRead", "3")
            reject_image(hook_bytes, b"AllowedUser", 0, ord("X"), "false", "ScopedRead", "3")
            scoped = subprocess.check_output(
                [soro, "emit-lean", hooks, "--checked-export", "is_user_allowed"], text=True)
            for old, new in [("501120", "501121"), ('"value","user"', '"value","token"'),
                             ("AllowedUser", "Allowed"), ("@renew", "@other")]:
                wrong = scoped.replace(old, new)
                self.assertNotEqual(wrong, scoped)
                check(f"""import ScopedRead
example : {wrong} ≠ ScopedRead.reviewed 3 := by decide +kernel
""")
            for add, j, e, call, effect, branch in [
                ("true", 7, 5, 30, 28, 80), ("false", 8, 6, 31, 29, 167)
            ]:
                args = f"{add} 3 18 {j} {e}"
                caller = bytes([32, 2, 16, 41, 26, 32, 0, 32, 1, 66, 4, 16, call])
                callback = bytes([16, 27, branch, 4, 64, 32, 0, 32, 1, 16, effect])
                for pattern, edits in [
                    (caller, [(1, 1), (3, 26), (6, 1), (10, 5), (12, 61 - call)]),
                    (callback, [(1, 26), (2, 247 - branch), (8, 0), (10, 57 - effect), (14, 1)]),
                ]:
                    for pos, new in edits:
                        reject_image(hook_bytes, pattern, pos, new, "true", "ScopedChange", args, add)
                fn = "allow_user" if add == "true" else "disallow_user"
                change = subprocess.check_output(
                    [soro, "emit-lean", hooks, "--checked-export", fn], text=True)
                for old, new in [("@is_user_allowed", "@renew"), ("'manager'", "'admin'"),
                                 ("@Membership", "@Other"), ("AllowedUser", "Allowed")]:
                    wrong = change.replace(old, new)
                    self.assertNotEqual(wrong, change)
                    check(f"""import ScopedChange
example : {wrong} ≠ ScopedChange.reviewed {add} 18 {j} {e} := by decide +kernel
""")
                batch = subprocess.check_output(
                    [soro, "emit-lean", hooks, "--checked-export", f"batch_{fn}s"], text=True)
                for old, new in [("@fold", "@map"), ('"value","users"', '"value","token"'),
                                 ('"call","' + fn.removesuffix("_user") + '"', '"call","other"')]:
                    wrong = batch.replace(old, new)
                    self.assertNotEqual(wrong, batch)
                    check(f"""import ScopedBatch
example : {wrong} ≠ ScopedBatch.reviewed {add} := by decide +kernel
""")
                back = bytes([call, 33, 4, 32, 5, 66, 128, 128, 128, 128, 16, 124])
                self.assertEqual(hook_bytes.count(back), 1)
                for offset, new in [(-60, 0), (-51, 1), (-41, 5), (-30, 88), (-28, 0),
                                    (-22, 4), (-12, 204), (-2, 6), (0, 61 - call),
                                    (2, 3), (10, 32), (15, 1), (22, 1)]:
                    damaged = bytearray(hook_bytes)
                    pos = damaged.index(back) + offset
                    self.assertNotEqual(damaged[pos], new)
                    damaged[pos] = new
                    check(f"""import ScopedBatch
set_option maxRecDepth 65536
set_option maxHeartbeats 30000000
def bs : WasmDecode.Bytes := {list(damaged)}
def md : WasmDecode.Bytes := {list(views.metadata(hook_bytes))}
def pair := Prod.mk <$> ScopedChange.decode {args} bs md <*> ScopedBatch.decode {add} bs md
example : pair.isSome = true := by decide +kernel
example : pair.any (fun p => ScopedBatch.accepts p.1 p.2) = false := by decide +kernel
""")
            # Reusing the sender in the second call loses recipient renewal.
            helper = bytes([32, 0, 32, 1, 16, 27, 33, 3, 32, 0, 32, 2, 16, 27])
            match = bytes([32, 3, 34, 7, 66, 4, 16, 15, 34, 6, 34, 8])
            project = bytes([34, 12, 167, 4, 126, 66, 1, 5, 32, 4, 32, 0])
            for needle, edits in [
                (helper, [(3, 2), (5, 26), (11, 1), (13, 26), (17, 4), (25, 3)]),
                (match, [(5, 5), (30, 82), (46, 1), (67, 1), (135, 129), (152, 1),
                         (211, 0), (272, 0)]),
                (project, [(6, 0), (9, 3), (11, 1), (13, 143), (40, 0), (67, 13),
                           (69, 30), (71, 167), (75, 132)]),
            ]:
                for pos, new in edits:
                    reject_image(hook_bytes, needle, pos, new, "true", "TransferKind", "3 13",
                                 module="TransferMatch")
            hook = subprocess.check_output(
                [soro, "emit-lean", hooks, "--checked-export", "on_transfer"], text=True)
            for old, new in [("Forced", "Standard"), ("Delegated", "Recovery"), ("388", "389"),
                             (".address", ".balance"), ("recipient", "sender"), ("||", "&&"),
                             ("@is_user_allowed", "@renew")]:
                wrong = hook.replace(old, new)
                self.assertNotEqual(wrong, hook)
                check(f"""import TransferKind
example : {wrong} ≠ TransferKind.reviewed 13 := by decide +kernel
""")
            wide = bytes([32, 1, 66, 255, 1, 131, 34, 3, 66, 11, 82, 32, 3, 66, 197, 0, 82])
            at = hook_bytes.index(wide)
            for pos, value in [(-7, 205), (9, 10), (14, 196), (29, 204), (37, 4)]:
                changed = bytearray(hook_bytes)
                self.assertNotEqual(changed[at + pos], value)
                changed[at + pos] = value
                check(f"""import EmptyHook
set_option maxRecDepth 65536
example : (ExportSlice.read "on_created".toUTF8.toList {list(views.metadata(hook_bytes))}
    {list(changed)}).any EmptyHook.accepts = false := by decide +kernel
""")
            with self.assertRaises(subprocess.CalledProcessError):
                subprocess.check_output([soro, "emit-lean", source, "--checked-export", "on_created"],
                                        stderr=subprocess.PIPE)
            upgrade_source = Path("examples/openzeppelin/upgradeable/lazy_v2.soro")
            upgrade_file = root / "upgrade.wasm"
            subprocess.run([soro, "build", upgrade_source, "--protocol", "30",
                            "--out", upgrade_file], check=True)
            upgrade = upgrade_file.read_bytes()
            # A different role, sibling target, membership branch, principal
            # or hash breaks the proof even though the ABI remains unchanged.
            gate_call = bytes([142, 238, 170, 214, 185, 182, 202, 1, 16, 27, 66, 2, 82, 69])
            change = bytes([32, 1, 16, 9, 26, 32, 0, 16, 10, 26])
            for needle, pos, new in [(gate_call, 1, 239), (gate_call, 9, 32),
                                     (gate_call, 12, 81), (change, 1, 0), (change, 6, 1)]:
                reject_image(upgrade, needle, pos, new, "true", "ManagerUpgrade")
            entry_upgrade = subprocess.check_output(
                [soro, "emit-lean", upgrade_source, "--checked-export", "upgrade"], text=True)
            wrong_role = entry_upgrade.replace("'manager'", "'minter'")
            self.assertNotEqual(wrong_role, entry_upgrade)
            check(f"""import ManagerUpgrade
example : {wrong_role} ≠ ManagerUpgrade.reviewed := by decide +kernel
""")
            version_write = bytes([16, 50, 66, 132, 128, 128, 128, 32, 66, 1, 16, 1, 26])
            points_put = bytes([142, 240, 249, 217, 203, 174, 3, 32, 1, 16, 3,
                                66, 142, 226, 234, 221, 154, 6, 32, 2])
            for needle, pos, new in [(version_write, 7, 16), (version_write, 9, 2),
                                     (points_put, 1, 241), (points_put, 8, 2)]:
                reject_image(upgrade, needle, pos, new, "true", "ScoreWrite")
            setter = subprocess.check_output(
                [soro, "emit-lean", upgrade_source, "--checked-export", "set_score"], text=True)
            wrong_version = setter.replace('"value","2","u32"', '"value","1","u32"')
            self.assertNotEqual(setter, wrong_version)
            check(f"""import ScoreWrite
example : {wrong_version} ≠ ScoreWrite.reviewed := by decide +kernel
""")
            default = bytes([5, 66, 132, 128, 128, 128, 16, 11, 66, 132, 128, 128, 128, 16, 81])
            migrate = bytes([32, 0, 32, 1, 66, 4, 16, 23, 26, 16, 2])
            select = bytes([16, 24, 5, 32, 3, 11, 11])
            field = bytes([142, 240, 249, 217, 203, 174, 3, 16, 6, 34, 6])
            for needle, pos, new, decoded in [
                (default, 6, 32, "true"), (default, 14, 82, "true"),
                (migrate, 5, 2, "true"), (migrate, 7, 32, "true"),
                (select, 1, 26, "false"), (select, 4, 0, "true"), (field, 1, 241, "true")
            ]:
                reject_image(upgrade, needle, pos, new, decoded, "ScoreRead")
            getter = subprocess.check_output(
                [soro, "emit-lean", upgrade_source, "--checked-export", "get_score"], text=True)
            for old, new in [(".points", ".level"), ("@set_score", "@get_score"),
                             ('"value","1","u32"', '"value","2","u32"')]:
                changed = getter.replace(old, new, 1)
                self.assertNotEqual(changed, getter)
                check(f"""import ScoreSource
set_option synthInstance.maxSize 512
example : {changed} ≠ ScoreRead.reviewed := by decide +kernel
""")
            legacy_source = Path("examples/openzeppelin/upgradeable/lazy_v1.soro")
            legacy_file = root / "legacy.wasm"
            subprocess.run([soro, "build", legacy_source, "--protocol", "30",
                            "--out", legacy_file], check=True)
            legacy = legacy_file.read_bytes()
            for needle, pos, new, decoded in [
                (bytes([16, 0, 16, 0, 16, 0, 16, 28]), 7, 29, "false"),
                (bytes([32, 7, 32, 8, 90, 13, 1]), 4, 84, "true"),
                (bytes([32, 12, 32, 13, 90, 13, 1]), 6, 0, "true"),
                (bytes([32, 5, 16, 12, 33, 8, 66, 4, 33, 7]), 1, 0, "true"),
                (bytes([66, 2, 16, 3, 26, 32, 1, 33, 5]), 1, 1, "true"),
            ]:
                reject_image(legacy, needle, pos, new, decoded, "RoleSeeds")
            seed = subprocess.check_output(
                [soro, "emit-lean", legacy_source, "--checked-export", "__constructor"], text=True)
            changed_seed = seed.replace('"@empty_vec"', '"@other"', 1)
            self.assertNotEqual(changed_seed, seed)
            check(f"""import RoleSeeds
example : {changed_seed} ≠ RoleSeeds.reviewed := by decide +kernel
""")
            for needle, pos, new, decoded in [
                (bytes([16, 55, 16, 1]), 1, 0, "false"),
                (bytes([32, 1, 16, 2, 66, 1, 16, 3]), 5, 2, "true"),
                (bytes([66, 4, 16, 2, 11, 66, 142]), 1, 2, "true"),
                (bytes([16, 55, 34, 1, 66, 1, 16, 4]), 1, 0, "true"),
                (bytes([16, 6, 34, 3, 167, 65, 4, 71]), 6, 5, "true"),
            ]:
                reject_image(legacy, needle, pos, new, decoded, "LegacyScore")
            for fn, put, old in [("set_score", "true", '"write"'),
                                 ("get_score", "false", '"@read_or"')]:
                entry = subprocess.check_output(
                    [soro, "emit-lean", legacy_source, "--checked-export", fn], text=True)
                altered = entry.replace(old, '"other"', 1)
                self.assertNotEqual(entry, altered)
                check(f"""import LegacyScore
example : {altered} ≠ LegacyScore.reviewed {put} := by decide +kernel
""")

            for needle, pos, new, decoded in [
                (bytes([16, 68, 26, 32, 0, 32, 1, 32, 2, 16, 71]), 4, 2, "true"),
                (bytes([16, 62, 66, 2, 82, 69, 4, 64, 32, 0, 32, 1, 32, 2, 16, 70]), 4, 81, "true"),
                (bytes([66, 4, 81, 4, 64, 32, 1, 16, 69]), 2, 82, "true"),
                (bytes([84, 69, 4, 64]), 0, 88, "true"),
                (bytes([16, 86, 32, 5, 66, 1, 16, 4]), 3, 0, "true"),
                (bytes([136, 124, 34, 6]), 1, 125, "true"),
                (b"role_granted", 0, ord("X"), "false"),
            ]:
                reject_image(data, needle, pos, new, decoded, "GrantImage")
            grant = subprocess.check_output(
                [soro, "emit-lean", source, "--checked-export", "grant_role"], text=True)
            for before, after in [('"<"', '"<="'), ('"256"', '"257"'), ('"+"', '"-"'),
                                  ('"@push"', '"@remove"'), ('"@is_some"', '"@is_none"')]:
                altered = grant.replace(before, after, 1)
                self.assertNotEqual(grant, altered)
                check(f"""import CheckedGrant
set_option maxRecDepth 65536
example : {altered} ≠ CheckedGrant.reviewed := by decide +kernel
""")

            # Alter each caller independently, delegation, move selection,
            # move arguments, cleanup condition and the event's data segment.
            for needle, pos, new, decoded in [
                (bytes([16, 68, 26, 32, 0, 32, 1, 32, 2, 16, 75]), 4, 2, "true"),
                (bytes([32, 1, 32, 0, 32, 1, 16, 75]), 7, 73, "true"),
                (bytes([16, 67, 34, 2, 66, 2, 82]), 6, 81, "true"),
                (bytes([32, 8, 32, 7, 82, 4, 64]), 4, 81, "true"),
                (bytes([32, 9, 32, 7, 16, 73, 26]), 3, 9, "true"),
                (bytes([66, 4, 81, 4, 64, 32, 1, 16, 74]), 2, 82, "true"),
                (b"role_revoked", 0, ord("X"), "false"),
            ]:
                reject_image(data, needle, pos, new, decoded, "RemovalImage")
            for export, own, before, after in [
                ("revoke_role", "false", '"logic","||"', '"logic","&&"'),
                ("revoke_role", "false", '"compare","!="', '"compare","=="'),
                ("revoke_role", "false", '"@remove"', '"@push"'),
                ("renounce_role", "true", '"auth",""', '"auth","scoped"'),
                ("renounce_role", "true", '"value","moved"', '"value","caller"'),
            ]:
                original = subprocess.check_output(
                    [soro, "emit-lean", source, "--checked-export", export], text=True)
                altered = original.replace(before, after, 1)
                self.assertNotEqual(original, altered)
                check(f"""import CheckedRemoval
set_option maxRecDepth 65536
example : {altered} ≠ CheckedRemoval.reviewed {own} := by decide +kernel
""")

            gate = subprocess.check_output([soro, "emit-lean", source, "--checked-export",
                                            "set_role_admin"], text=True)
            renounce = subprocess.check_output([soro, "emit-lean", source, "--checked-export",
                                                "renounce_admin"], text=True)
            self.assertEqual(proof.count(renounce), 1)
            weak = renounce.replace('">"', '">="')
            self.assertNotEqual(weak, renounce)
            check(f"""import CheckedRenounce
example : {weak} ≠ CheckedRenounce.reviewed := by decide +kernel
""")
            # Leave the authorization frame intact, but change the comparison,
            # extension, error, deletion classes, event address or symbol.
            deletes = bytes([66, 0, 16, 24, 26, 16, 9, 66, 142, 230, 174, 185, 202,
                             1, 16, 10, 66, 2, 16, 24, 26])
            event = bytes([224, 37, 66, 132, 128, 128, 128, 240, 1, 16, 3, 16, 10, 32, 0, 16, 10])
            compare = bytes([32, 4, 86, 173, 11, 80])
            def reject_tail(caller, image, needle, pos, new):
                self.assertEqual(data.count(needle), 1)
                damaged = bytearray(data)
                self.assertNotEqual(damaged[data.index(needle) + pos], new)
                damaged[data.index(needle) + pos] = new
                self.assertEqual(views.metadata(damaged), views.metadata(data))
                check(f"""import {image}
set_option maxRecDepth 65536
set_option maxHeartbeats 30000000
def bs : WasmDecode.Bytes := {list(damaged)}
def md : WasmDecode.Bytes := {list(views.metadata(data))}
example : (AdminImage.decode .{caller} bs md).any (AdminImage.accepts .{caller}) = true :=
  by decide +kernel
example : {image}.verified bs md = false := by decide +kernel
""")

            for needle, pos, new in [
                (compare, 2, 90), (compare, 3, 172),
                (bytes([144, 251, 1, 16, 1, 0, 11]), 0, 160),
                (deletes, 1, 2), (deletes, 17, 0), (event, 14, 1),
                (b"admin_renounced", 0, ord("X")), (b"PendingAdmin", 0, ord("X")),
            ]:
                reject_tail("renounce", "RenounceImage", needle, pos, new)
            # Invert the tagged-zero test, change the cancellation arity,
            # repeat the address argument or put it in place of the old admin.
            cancel = bytes([32, 1, 66, 4, 81, 4, 126, 32, 0, 16, 80])
            subtract = bytes.fromhex("01017e200042208820014220887d220242ffffffff0f560440000b20024220864204840b")
            for needle, pos, new in [
                (cancel, 4, 82), (cancel, 10, 81),
                (subtract, 13, 124),  # Replace checked subtraction by addition.
                (bytes([32, 0, 32, 1, 16, 81, 11, 26]), 3, 0),
                (bytes([16, 10, 32, 2, 16, 10, 16, 11, 66, 142, 230, 174, 185]), 3, 0),
            ]:
                reject_tail("transfer", "TransferImage", needle, pos, new)
            # Preserve the outer caller and the checked subtraction helper.
            # Change the address guard, comparison, deletion, inclusive
            # bounds, second clock read, write class or renewal target.
            for needle, pos, new in [
                (bytes([34,4,66,255,1,131,66,205,0,82,4,64,0,11,32,4,32,0,16,8]), 7, 204),
                (bytes([32,4,32,0,16,8,66,0,81,69,4,64]), 8, 82),
                (bytes([16,10,66,0,16,24,26,66,2,11]), 3, 1),
                (bytes([32,1,16,25,88,4,126,32,1,16,26,90,173]), 4, 84),
                (bytes([32,1,16,25,88,4,126,32,1,16,26,90,173]), 11, 86),
                (bytes([32,1,16,26,16,89,33,2]), 3, 25),
                (bytes([32,1,16,12,66,0,16,4,26,16,9]), 5, 1),
                (bytes([66,0,32,2,32,2,16,7,26,66,2,11]), 5, 1),
            ]:
                reject_tail("transfer", "TransferLocals", needle, pos, new)
            # Reject strict expiry at equality and authorization of the
            # current administrator instead of the pending account.
            accept = subprocess.check_output([soro, "emit-lean", source, "--checked-export",
                                              "accept_admin_transfer"], text=True)
            self.assertEqual(proof.count(accept), 1)
            for before, after in [('"<="', '"<"'), ('"auth",""', '"auth","scoped"'),
                                  ('"delete","$roles_pending"', '"delete","$roles_chief"'),
                                  ('"previous_admin"', '"next_admin"'), ('2203⟩', '2200⟩')]:
                changed = accept.replace(before, after)
                self.assertNotEqual(accept, changed)
                check(f"""import CheckedAccept
example : {changed} ≠ CheckedAccept.reviewed := by decide +kernel
""")
            for needle, pos, new in [
                (bytes.fromhex("2206a74104470440000b20065845"), 12, 84),
                (bytes.fromhex("220742ff018342cd00520440000b200710021a1009"), 15, 2),
            ]:
                self.assertEqual(data.count(needle), 1)
                damaged = bytearray(data)
                damaged[data.index(needle) + pos] = new
                check(f"""import AcceptImage
set_option maxRecDepth 65536
set_option maxHeartbeats 30000000
def bs : WasmDecode.Bytes := {list(damaged)}
def md : WasmDecode.Bytes := {list(views.metadata(data))}
example : (ExportSlice.read AcceptImage.name md bs).isSome = true := by decide +kernel
example : AcceptImage.verified bs md = false := by decide +kernel
""")
            transfer = subprocess.check_output([soro, "emit-lean", source, "--checked-export",
                                                "transfer_admin_role"], text=True)
            self.assertEqual(proof.count(transfer), 1)
            for before, after in [('">="', '">"'),
                                  ('"InvalidPendingAccount",2202', '"InvalidPendingAccount",2200'),
                                  ('"checked","-"', '"checked","+"')]:
                altered = transfer.replace(before, after)
                self.assertNotEqual(transfer, altered)
                check(f"""import CheckedTransfer
example : {altered} ≠ CheckedTransfer.reviewed := by decide +kernel
""")
            self.assertEqual(proof.count(gate), 1)
            wrong = gate.replace('2001,"","admin"', '2001,"scoped","admin"')
            self.assertNotEqual(gate, wrong)
            swapped = gate.replace('"old","admin_role"⟩', '"admin_role","old"⟩')
            check(f"""import CheckedSetter
example : {wrong}.gate ≠ AdminFrames.expected .setRole := by decide +kernel
example : {swapped} ≠ CheckedSetter.reviewed := by decide +kernel
""")
            # Keep the decoded gate intact and change just the fallback,
            # write argument, previous value, or a literal in the event.
            for needle, pos, new in [
                (bytes([5, 66, 14, 11, 33, 8]), 2, 2),
                (bytes([198, 233, 29, 32, 0, 16, 85, 32, 1, 66, 1, 16, 4, 26, 16, 9, 66, 132, 128, 128]), 8, 0),
                (bytes([32, 8, 16, 12, 66, 132]), 1, 1),
                (b"role_admin_changed", 0, ord("X")),
                (b"previous_admin_role", 0, ord("X")),
                (b"new_admin_role", 0, ord("X")),
            ]:
                reject_tail("setRole", "SetterImage", needle, pos, new)
            # Redirect authorization to a different unary import, change the
            # contract error, and independently corrupt the three call sites.
            grant = bytes([34, 2, 16, 2, 26, 32, 2, 11])
            absent = bytes([5, 66, 131, 128, 128, 128, 144, 250, 1, 16, 1, 0, 11, 34, 2])
            for caller, needle, pos, new in [
                ("renounce", grant, 3, 16), ("transfer", absent, 6, 160),
                ("setRole", bytes([16, 78, 33, 4]), 3, 3),
                ("transfer", bytes([16, 78, 33, 2]), 1, 79),
                ("renounce", bytes([16, 78, 33, 0]), 3, 1),
            ]:
                self.assertEqual(data.count(needle), 1)
                damaged = bytearray(data)
                damaged[data.index(needle) + pos] = new
                self.assertEqual(views.metadata(damaged), views.metadata(data))
                check(f"""import AdminImage
set_option maxRecDepth 65536
set_option maxHeartbeats 30000000
def candidate := AdminImage.decode .{caller} {list(damaged)} {list(views.metadata(data))}
example : candidate.any (AdminImage.accepts .{caller}) = false := by decide +kernel
""")

            member = subprocess.check_output([soro, "emit-lean", source, "--checked-export",
                                              "get_role_member"], text=True)
            self.assertEqual(proof.count(member), 1)
            fields = member.replace('"role","index","key"', '"index","role","key"')
            code = member.replace(",2002,", ",2003,")
            check(f"""import CheckedMember
example : {fields} ≠ CheckedMember.reviewed := by decide +kernel
example : {code} ≠ CheckedMember.reviewed := by decide +kernel
""")
            # Reuse role for the index, change error 2002 to 2003, then
            # separately perturb the renewal target and the returned local.
            record = bytes([16, 11, 66, 142, 212, 177, 250, 13, 32, 0, 16, 12,
                            66, 142, 250, 234, 244, 236, 5, 32, 1, 16, 12, 33, 3])
            abort = bytes([5, 66, 131, 128, 128, 128, 160, 250, 1, 16, 1, 0, 11, 33, 6])
            renewal = bytes([16, 85, 66, 1, 66, 132, 128, 128, 128, 128, 240, 221, 11,
                             66, 132, 128, 128, 128, 128, 224, 238, 11, 16, 7, 26, 32, 6, 11])
            for needle, pos, new in [(record, 20, 0), (abort, 6, 176),
                                     (renewal, 18, 144), (renewal, 26, 3)]:
                reject_image(data, needle, pos, new, "true", "MemberImage")

            triple = bytes([65, 208, 2, 32, 0, 55, 3, 0, 65, 216, 2, 32, 1, 55, 3, 0,
                            65, 224, 2, 32, 2, 55, 3, 0])
            reject_image(data, triple, 20, 1, "false")
            missing = bytes([34, 4, 167, 65, 4, 71, 4, 64, 0, 11, 32, 4, 5, 66, 2, 11, 11])
            reject_image(data, missing, 14, 4, "true")
            inline = root / "inline.wasm"
            subprocess.run([soro, "build", "examples/openzeppelin/confidential/allowlist_policy.soro",
                            "--out", inline], check=True)
            pushes = bytes([66, 142, 212, 177, 186, 135, 183, 206, 0, 16, 3, 32, 0, 16, 3,
                            32, 1, 16, 3, 34, 3])
            reject_image(inline.read_bytes(), pushes, 16, 0, "true")
            probe = bytes([16, 58, 34, 1, 66, 1, 16, 7, 167, 4, 126])
            for pos, value in [(-46, 177), (-37, 161), (-30, 0), (5, 2), (14, 27),
                               (17, 1), (51, 1), (53, 26)]:
                reject_image(inline.read_bytes(), probe, pos, value, "true", "ListedRead", "4")
            policy = Path("examples/openzeppelin/confidential/allowlist_policy.soro")
            seed = bytes([16, 32, 33, 6, 32, 7])
            for pos, value in [(-157, 32), (-57, 7), (-27, 0), (-19, 11), (-11, 204),
                               (1, 33), (7, 129), (16, 1), (58, 0), (142, 0), (160, 11),
                               (178, 32), (189, 125), (224, 1), (243, 204), (266, 45)]:
                reject_image(inline.read_bytes(), seed, pos, value, "true", "ManagerSeeds", "9 10 11")
            constructor = subprocess.check_output(
                [soro, "emit-lean", policy, "--checked-export", "__constructor"], text=True)
            for old in ["'manager'", "$roles_seed_role", "@$roles_grant", "AdminNotSet"]:
                altered = constructor.replace(old, "other")
                self.assertNotEqual(constructor, altered)
                check(f"""import ManagerSeeds
example : {altered} ≠ ManagerSeeds.reviewed 9 10 11 := by decide +kernel
""")
            guard = bytes([16, 58, 34, 2, 66, 1, 16, 7, 80])
            for mode, index, label, mutations in [
                ("true", 0, b"user_allowed", [(-131, 1), (-103, 4), (-12, 31), (8, 167), (14, 23)]),
                ("false", 1, b"user_disallowed", [(-83, 2), (-52, 4), (53, 0), (75, 80), (81, 22)]),
            ]:
                args = f"{mode} 8 {index}"
                for pos, value in mutations:
                    reject_image(inline.read_bytes(), guard, pos, value, "true", "ListedWrite", args, mode)
                reject_image(inline.read_bytes(), label, 0, 120, "false", "ListedWrite", args, mode)
                fn = "allow" if mode == "true" else "disallow"
                projection = subprocess.check_output(
                    [soro, "emit-lean", policy, "--checked-export", fn], text=True)
                for old in ["'manager'", label.decode()]:
                    altered = projection.replace(old, "other")
                    self.assertNotEqual(projection, altered)
                    check(f"""import ListedWrite
example : {altered} ≠ ListedWrite.reviewed {args} := by decide +kernel
""")
            for fn, old, new, expected in [
                ("allowed", "518400", "518401", "ListedRead.reviewed 4"),
                ("is_authorized", '"@allowed"', '"@renew"', "ListedRead.wrapper"),
            ]:
                projection = subprocess.check_output(
                    [soro, "emit-lean", policy, "--checked-export", fn], text=True)
                altered = projection.replace(old, new)
                self.assertNotEqual(projection, altered)
                check(f"""import ListedRead
example : {altered} ≠ {expected} := by decide +kernel
""")

            count = subprocess.check_output([soro, "emit-lean", source, "--checked-export",
                                             "get_role_member_count"], text=True)
            self.assertEqual(proof.count(count), 1)
            changed = count.replace("⟩,0⟩", "⟩,1⟩")
            self.assertNotEqual(count, changed)
            check(f"""import CheckedCount
example : {changed} ≠ CheckedCount.reviewed := by decide +kernel
""")
            # Change the data without touching the caller, then redirect
            # only the initial symbol pointer, then return void on absence.
            reject_image(data, b"RoleAccountsCount", 16, ord("s"), "true", "CountImage")
            address = bytes([66, 132, 128, 128, 128, 208, 16, 66, 132, 128, 128,
                             128, 144, 2, 16, 3, 32, 0, 16, 85, 34, 2])
            reject_image(data, address, 5, 224, "true", "CountImage")
            zero = missing[:-3] + bytes([4, 11, 11])
            reject_image(data, zero, 14, 2, "true", "CountImage")

            # For groups the logical location uses a '#' prefix, but
            # only the unprefixed symbol belongs in the WASM key.
            groups = subprocess.check_output([soro, "emit-lean", source, "--checked-export",
                                              "get_existing_roles"], text=True)
            self.assertEqual(proof.count(groups), 1)
            wrong = groups.replace("#ExistingRoles", "ExistingRoles")
            self.assertNotEqual(groups, wrong)
            check(f"""import CheckedGroups
example : {wrong} ≠ CheckedGroups.reviewed := by decide +kernel
""")
            reject_image(data, b"ExistingRoles", 0, ord("e"), "true", "GroupImage")
            empty = bytes([34, 2, 66, 255, 1, 131, 66, 203, 0, 82, 4, 64, 0, 11,
                           32, 2, 5, 16, 9, 11, 11])
            reject_image(data, empty, 17, bytes([66, 2]), "true", "GroupImage")
            reject_image(data, empty, 7, 205, "true", "GroupImage")

            # Relocate both stores and the vector import together. The
            # helper remains valid, but now overwrites the symbol at 133.
            original = bytes([65, 192, 2, 32, 0, 55, 3, 0, 65, 200, 2, 32, 1, 55, 3, 0,
                              66, 132, 128, 128, 128, 128, 40])
            self.assertEqual(data.count(original), 1)
            overlap = bytearray(original)
            overlap[1:3] = bytes([136, 1])
            overlap[9:11] = bytes([144, 1])
            overlap[-1] = 17
            damaged = data.replace(original, overlap)
            self.assertEqual(views.metadata(damaged), views.metadata(data))
            check(f"""import CountImage
set_option maxRecDepth 65536
set_option maxHeartbeats 30000000
def img := CountImage.decode {list(damaged)} {list(views.metadata(data))}
example : (img.map fun i => (i.ptr, i.helper.ptr,
    CheckedCount.bytes (CountImage.initial i) i.ptr 17 == CheckedCount.literal,
    CountImage.accepts i)) = some (133, 136, true, false) := by decide +kernel
""")
            role = subprocess.check_output([soro, "emit-lean", source, "--checked-export",
                                            "get_role_admin"], text=True)
            self.assertEqual(proof.count(role), 1)
            check(proof.replace(role, role.replace("1537920", "1537921")), "entry = reviewed")

            # Change the low payload bit of the threshold, then separately
            # replace the second vector word with a duplicate of the first.
            renew = bytes([16, 85, 66, 1, 66, 132, 128, 128, 128, 128, 240, 221, 11,
                           66, 132, 128, 128, 128, 128, 224, 238, 11, 16, 7, 26, 11,
                           66, 142, 230, 174, 185, 202, 209, 198, 233, 29])
            helper = bytes([65, 192, 2, 32, 0, 55, 3, 0, 65, 200, 2, 32, 1, 55, 3, 0])
            for needle, pos, mask, decoded in [(renew, 9, 16, "true"), (helper, 12, 1, "false")]:
                self.assertEqual(data.count(needle), 1)
                damaged = bytearray(data)
                damaged[data.index(needle) + pos] ^= mask
                self.assertEqual(views.metadata(damaged), views.metadata(data))
                altered = views.admin(soro, source, bytes(damaged), interface)
                check(altered.split("def entry : Entry")[0] + f"""
def candidate := IndexedImage.decode wasm metadata
example : candidate.isSome = {decoded} := by decide +kernel
example : candidate.any IndexedImage.accepts = false := by decide +kernel
end AdminView
""")
