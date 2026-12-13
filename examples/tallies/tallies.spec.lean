import examples.tallies.tallies

open Soro Soro_Tallies

-- This theorem is about every initial tally and every in-range amount.
-- Use the simple allow-list policy here, not a custom authorization oracle.
theorem increment_requires_auth (s : State) (user : Address) (amount : Int)
    (valid : inRange 32 false amount = true)
    (policy : s.permit = none) (denied : s.allowed.contains user = false)
    (root : s.ancestors = []) (noGrants : s.credentials = []) :
    (entry_increment user amount).run s = .error .unauthorized := by
  simp only [entry_increment, f_increment, authorize, Auth.check, valid, policy, denied,
    Auth.useChild, root, noGrants,
    SoroM.run_bind, SoroM.run_modify, SoroM.run_get, Bool.not_true,
    Bool.false_eq_true, ↓reduceIte]
  rfl

theorem failed_increment_rolls_back (s : State) (user : Address) (amount : Int)
    (reason : Failure) (h : (entry_increment user amount).run s = .error reason) :
    (step (entry_increment user amount) s).2 = s := by
  simp [step, h]

#print axioms increment_requires_auth
#print axioms failed_increment_rolls_back
