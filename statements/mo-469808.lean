import Mathlib
/-! # Bounds on the number of Machin-like formulas
https://mathoverflow.net/questions/469808

Exponential lower bound, even for unit coefficients and distinct denominators counted in increasing order.
-/
namespace OMA.S_mo_469808
noncomputable def angle (x : ℕ) := Real.arctan (1 / (x : ℝ))
def solutions (n : ℕ) : Set (List ℕ) := {l | l.length = n ∧ l.Pairwise (· < ·) ∧ (∀ x ∈ l, 0 < x) ∧ (l.map angle).sum = Real.pi / 4}
theorem main : ∀ n : ℕ, 2 ≤ n → ∃ s : Finset (List ℕ), (↑s : Set (List ℕ)) ⊆ solutions n ∧ 2 ^ ((n-2)/2) ≤ s.card := by sorry
end OMA.S_mo_469808
