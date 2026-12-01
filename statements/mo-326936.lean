import Mathlib

/-! # Weighted vertex coloring of hypergraphs
https://mathoverflow.net/questions/326936
-/
namespace OMA.S_mo_326936

/-- Distinct vertices sharing a hyperedge with `v`. -/
def neighbors {n : ℕ} (E : Finset (Finset (Fin n))) (v : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun u => u ≠ v ∧ ∃ e ∈ E, v ∈ e ∧ u ∈ e

/-- The maximum total weight of a closed hypergraph neighborhood suffices. -/
theorem main : ∀ (n : ℕ) (E : Finset (Finset (Fin n))) (w : Fin n → ℕ),
    (∀ e ∈ E, 2 ≤ e.card) → ∀ k : ℕ,
    (∀ v, w v + (∑ u ∈ neighbors E v, w u) ≤ k) →
    ∃ C : Fin n → Finset (Fin k), (∀ v, (C v).card = w v) ∧
      ∀ e ∈ E, ∀ c : Fin k, ¬ (∀ v ∈ e, c ∈ C v) := by
  sorry

end OMA.S_mo_326936
