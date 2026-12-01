import Mathlib

/-! # Gray Code for Combinations
https://mathoverflow.net/questions/306781 -/
namespace OMA.S_mo_306781

def Exchange {α : Type*} [DecidableEq α] (a b : Finset α) : Prop :=
  ∃ u ∈ a, ∃ v ∉ a, b = insert v (a.erase u)

theorem main : ∀ {α : Type*} [DecidableEq α] (s : Finset α) (k : ℕ),
    ∃ L : List (Finset α), L.Nodup ∧ (∀ t, t ∈ L ↔ t ⊆ s ∧ t.card = k) ∧ L.IsChain Exchange := by sorry

end OMA.S_mo_306781
