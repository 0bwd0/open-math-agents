import Mathlib
/-! # Popular elements in cross-intersecting families
https://mathoverflow.net/questions/106542 -/
namespace OMA.S_mo_106542
/-- Finite index types enumerate each family without repetitions (by Spernerness). -/
def Good {V I : Type} [Fintype V] [Fintype I] (A : I → Finset V) (t : ℕ) : Prop :=
  (∀ v, ∃ i, v ∈ A i) ∧ (∀ i, (A i).card ≤ t) ∧ ∀ i j, A i ⊆ A j → i = j
noncomputable def degree {V I : Type} [Fintype I] (A : I → Finset V) (v : V) : ℕ := by
  classical exact (Finset.univ.filter fun i => v ∈ A i).card
/-- The improvement factor over 1/t must eventually exceed each fixed M. -/
theorem main : ∀ C d M : ℕ, ∃ N : ℕ, ∀ (V I J : Type) [Fintype V] [Fintype I] [Fintype J]
  (A : I → Finset V) (B : J → Finset V) (t : ℕ),
  0 < Fintype.card V → N ≤ Fintype.card V → N ≤ t → t ≤ C * (Fintype.card V).log2 →
  Fintype.card I + Fintype.card J ≤ (Fintype.card V)^d → Good A t → Good B t →
  (∀ i j, ∃ v, v ∈ A i ∧ v ∈ B j) → ∃ v, M * Fintype.card I ≤ t * degree A v ∨ M * Fintype.card J ≤ t * degree B v := by sorry
end OMA.S_mo_106542
