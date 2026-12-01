import Mathlib
/-! # Dynamical obstruction for a vector field to have a harmonic divergence
https://mathoverflow.net/questions/454947

A simultaneous counterexample on the analytic real line. Write the volume form
as `f dx` and the metric as `s² dx²`. The divergence is `(f X)'/f` and the
Laplace–Beltrami operator on `u` is `(u'/s)'/s`. Even allowing the two
choices independently does not work (hence neither `s=1` nor `f=s` works).
-/
namespace OMA.S_mo_454947
open scoped ContDiff
noncomputable def divX (f X : ℝ → ℝ) (x : ℝ) := deriv (fun t => f t * X t) x / f x
theorem main : ∃ X : ℝ → ℝ, AnalyticOnNhd ℝ X Set.univ ∧
  ∀ f s : ℝ → ℝ, ContDiff ℝ ∞ f → (∀ x, f x ≠ 0) → ContDiff ℝ ∞ s → (∀ x, 0 < s x) →
  ¬ ∀ x, deriv (fun t => deriv (divX f X) t / s t) x / s x = 0 := by sorry
end OMA.S_mo_454947
