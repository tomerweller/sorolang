import Lean

open Lean Meta
namespace Soro.Report

-- Read the elaborated theorem terms rather than grep for imports or tactic
-- names. Include private proof steps so the dependency graph is traversable.
private def project (name : Name) : Bool :=
  [`examples, `Interfaces, `Proofs, `SoroHost].any (·.isPrefixOf name) ||
    (name.getPrefix.isAnonymous && name.toString.endsWith "Spec")

private def describe (env : Environment) (mod : Name) (info : TheoremVal) : MetaM Json := do
  let mut deps := #[]
  for n in info.value.getUsedConstants do
    let some idx := env.getModuleIdxFor? n | continue
    if project env.header.moduleNames[idx.toNat]! && (env.find? n).any (·.isTheorem) then
      deps := deps.push n.toString
  let axioms ← collectAxioms info.name
  if axioms.contains ``sorryAx then throwError "Incomplete proof: {info.name}"
  let premises ← forallTelescope info.type fun xs _ => do
    let mut out := #[]
    for x in xs do
      let ty ← inferType x
      if ← isProp ty then out := out.push (← ppExpr ty).pretty
    return out
  return Json.mkObj [
    ("module",toJson mod.toString), ("name",toJson info.name.toString),
    ("statement",toJson (← ppExpr info.type).pretty), ("premises",toJson premises),
    ("uses",toJson (deps.qsort (· < ·))), ("axioms",toJson (axioms.map Name.toString))]

def generate (path : String) : MetaM Unit := do
  let env ← getEnv
  let mut rows := #[]
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if !project mod then continue
    for c in data.constants do
      let .thmInfo info := c | continue
      rows := rows.push (← describe env mod info)
  if rows.isEmpty then throwError "No proof declarations found"
  IO.FS.writeFile path (Json.arr rows).pretty
end Soro.Report
