import Mathlib

open MeasureTheory Set

namespace OMA.S_mo_319399

/-- Integral equation with kernel defined in a rectangle.
For the smooth kernel identically one, arbitrary continuous data on [2,4]
can occur in homogeneous solutions at every positive parameter, in contrast
to the finite-dimensional nullspace of a Fredholm operator.
https://mathoverflow.net/questions/319399 -/
theorem main : ∀ l : ℝ, 0 < l → ∀ h : ℝ → ℝ, ContinuousOn h (Icc 2 4) →
    ∃ f : ℝ → ℝ, ContinuousOn f (Icc 0 4) ∧ EqOn f h (Icc 2 4) ∧
      ∀ x ∈ Ioo (0 : ℝ) 1, f x + l * (∫ s in Icc (0 : ℝ) 4, (1 : ℝ) * f s) = 0 := by
  sorry

end OMA.S_mo_319399
