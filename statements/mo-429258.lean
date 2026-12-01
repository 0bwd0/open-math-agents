import Mathlib
/-! # Help with this irrationality proof
Source: https://mathoverflow.net/questions/429258
-/
namespace OMA.S_mo_429258
theorem main : ∀ (x : ℝ) (a b : ℕ → ℤ) (c : ℕ → ℝ),
  (∀ n, (a n : ℝ) * x * Real.pi + b n = c n) →
  (∀ n, 0 < c n ∧ c n < 1 / (n.factorial : ℝ)) → Irrational x := by sorry
end OMA.S_mo_429258
