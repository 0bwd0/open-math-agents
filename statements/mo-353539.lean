import Mathlib

/-! # About generalized binomial theorem and Grünwald–Letnikov fractional derivative
https://mathoverflow.net/questions/353539

Obstruction to the proposed limit: for each positive step size the scaled inner
binomial series of every nonconstant Dirichlet mode diverges at nonintegral order.
-/
namespace OMA.S_mo_353539

noncomputable def gbinom (a : ℝ) : ℕ → ℝ
  | 0 => 1
  | n + 1 => gbinom a n * (a - (n : ℝ)) / (n + 1 : ℝ)

theorem main : ∀ (a : ℝ), 0 < a → (∀ n : ℕ, a ≠ (n : ℝ)) →
    ∀ k : ℕ, 2 ≤ k → ∀ h : ℝ, 0 < h →
      ¬ Summable (fun m : ℕ => gbinom a m * (-((k : ℝ) ^ h)) ^ m / h ^ a) := by sorry

end OMA.S_mo_353539
