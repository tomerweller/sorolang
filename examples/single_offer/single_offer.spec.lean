import examples.single_offer.single_offer
import Interfaces.Fungible

open Soro Soro_SingleOffer Soro.Proof Soro.Fungible
namespace SingleOffer

set_option maxHeartbeats 1000000

-- A second consumer uses the same transfer law without importing either
-- Swap or a token implementation. Its own offer is in typed local storage.
theorem withdraw (s : State) (offer : R_Offer) (token : Address) (n : Int) (book : Book)
    (localState : s.linked = false) (stored : s.s_current = some offer)
    (plain : Plain offer.f_seller)
    (law : Spec book s.hooks.call_Token_transfer token (deployment s.toWorld) s.route) :
    Ensures s (entry_withdraw token n) fun _ t =>
      0 ≤ n ∧ ∀ asset a, book t.cells asset a = book s.cells asset a +
        delta token s.self offer.f_seller n asset a := by
  unfold entry_withdraw f_withdraw f_get_offer storageRead recordObs
  soro_steps
  all_goals try solve | simp_all only [Bool.false_eq_true]
  all_goals
    dsimp only
    simp only [stored,readM]
    soro_steps
  all_goals
    apply authorize_rule
    · intro w hw
      obtain ⟨cells,_,i,a⟩ := auth_effect hw
      have stable : deployment w = deployment s.toWorld := by
        unfold deployment
        rw [i,a]
      apply bind_rule
      apply get_rule
      soro_call ordinary_rule using (law s.self offer.f_seller n _ ⟨plain,stable,rfl⟩)
      rintro _ post _ ⟨pos,_⟩ ⟨_,effect⟩
      apply pure_rule
      dsimp only [observed] at effect cells
      rw [cells] at effect
      exact ⟨pos,effect⟩
end SingleOffer
