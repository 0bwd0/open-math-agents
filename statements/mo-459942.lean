import Mathlib

/-! # On the decay of a supersolution of a Sturm Liouville eigenvalue problem
https://mathoverflow.net/questions/459942
-/
namespace OMA.S_mo_459942

noncomputable def op (u : ℝ → ℝ) (x : ℝ) : ℝ :=
  (1 + x^2) * deriv (deriv u) x + 3*x*deriv u x + u x

theorem main : ¬ ∃ u : ℝ → ℝ, ContDiff ℝ 2 u ∧
    ((∀ x, 0 ≤ op u x) ∨ (∀ x, op u x ≤ 0)) ∧
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, (1/C)*u x ≤ 1/(x^2+1) ∧ 1/(x^2+1) ≤ C*u x := by sorry

end OMA.S_mo_459942
