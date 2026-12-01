import Mathlib

namespace OMA.S_mo_225732

/-- https://mathoverflow.net/questions/225732
For an n-element antichain, every chain has at most one element, so its
chain polytope is exactly the unit cube: nonnegativity together with all
chain inequalities is equivalent to 0≤gᵢ≤1 for every coordinate. This
identifies the polytope in this special case, without classifying its faces
for arbitrary posets. -/
theorem main : ∀ (n : ℕ) (g : Fin n → ℝ),
    ((∀ i, 0 ≤ g i) ∧
      ∀ S : Finset (Fin n), S.card ≤ 1 → (∑ i ∈ S, g i) ≤ 1) ↔
    (∀ i, 0 ≤ g i ∧ g i ≤ 1) := by
  sorry

end OMA.S_mo_225732
