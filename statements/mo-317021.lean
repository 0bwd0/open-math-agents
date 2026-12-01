import Mathlib
/-! # A special integral equation of Volterra type
https://mathoverflow.net/questions/317021

A sufficient kernel condition is a nonzero real exponential kernel on the interval.
-/
namespace OMA.S_mo_317021
open MeasureTheory Set

theorem main : ∀ (T : ℝ), 0 < T → T ≤ 1 → ∀ a f : ℝ → ℝ,
    MemLp a 2 (volume.restrict (Ioc 0 T)) → MemLp f 2 (volume.restrict (Ioc 0 T)) →
    (∃ c b : ℝ, c ≠ 0 ∧ ∀ s ∈ Icc 0 T, a s = c * Real.exp (b*s)) →
    (∀ᵐ t ∂volume.restrict (Ioc 0 T), f t * (∫ s in (0:ℝ)..t, a s) +
      (∫ s in (0:ℝ)..t, a (t-s) * f s) = 0) →
    ∀ᵐ t ∂volume.restrict (Ioc 0 T), f t = 0 := by sorry
end OMA.S_mo_317021
