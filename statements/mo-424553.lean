import Mathlib
/-! # ε-net for the set of distributions
https://mathoverflow.net/questions/424553 -/
namespace OMA.S_mo_424553
abbrev Dist (n : ℕ) := {p : Fin n → ℝ // (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1}
noncomputable def tv {n : ℕ} (p q : Dist n) := (∑ i, |p.val i - q.val i|) / 2
theorem main : ∀ (a : ℝ), 0 < a → ∀ d : ℕ, ∀ᶠ n : ℕ in Filter.atTop, ∀ C : Finset (Dist n), (∀ p, ∃ q ∈ C, tv p q ≤ 1 - 1 / Real.log n ^ a) → n ^ d < C.card := by sorry
end OMA.S_mo_424553
