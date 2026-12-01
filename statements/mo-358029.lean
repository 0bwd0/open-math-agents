import Mathlib
/-! # Failure in numerical experiment of singular integral equation?
https://mathoverflow.net/questions/358029 -/
namespace OMA.S_mo_358029
open MeasureTheory
noncomputable def arg (x : ℝ) := 4 * Real.sin (x / 2) ^ 2
noncomputable def kernel (x : ℝ) := -(Real.log (arg x) - 1) / (2 * Real.pi)
noncomputable def mode (n : ℤ) (t : ℝ) := Complex.exp ((n : ℂ) * t * Complex.I)
noncomputable def integrand (n : ℤ) (t s : ℝ) : ℂ := kernel (t-s) * mode n s * mode 1 t
/-- The logarithm receives zero on the diagonal. Nevertheless the inner integrals exist,
and the un-conjugated Fourier test in the programs gives zero at every positive frequency. -/
theorem main : (∀ t : ℝ, arg (t-t) = 0) ∧ ∀ n : ℤ, 0 < n →
    (∀ t : ℝ, IntervalIntegrable (integrand n t) volume 0 (2 * Real.pi)) ∧
    (∫ t in 0..2 * Real.pi, ∫ s in 0..2 * Real.pi, integrand n t s) = 0 := by sorry
end OMA.S_mo_358029
