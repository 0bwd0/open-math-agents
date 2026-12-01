import Mathlib

/-! # Can a function and its Fourier transform both vanish on a convex cone?
https://mathoverflow.net/questions/482613

We take the cone to be the closed first quadrant in the plane, and use the
ordinary Fourier integral of a continuous integrable (hence tempered) function.
-/
namespace OMA.S_mo_482613
open MeasureTheory
open scoped FourierTransform
noncomputable def planeFT (f : ℝ × ℝ → ℂ) (w : ℝ × ℝ) : ℂ :=
  ∫ p : ℝ × ℝ, Real.fourierChar (-(p.1*w.1+p.2*w.2)) • f p

theorem main : ∃ f : ℝ × ℝ → ℂ, Continuous f ∧ Integrable f ∧ (∃ p, f p ≠ 0) ∧
    ∀ p : ℝ × ℝ, 0 ≤ p.1 → 0 ≤ p.2 → f p = 0 ∧ planeFT f p = 0 := by sorry
end OMA.S_mo_482613
