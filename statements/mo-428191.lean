import Mathlib

/-!
Source: https://mathoverflow.net/questions/428191
Formalization: AI-generated with Codex, submitted by @Genbox.

The identity map on the unit sphere is 1-Lipschitz. Under any probability
measure supported there with mean zero, its distance from its mean equals
one almost surely, so the deviation probability above 1/2 is one. Uniform
sphere measure has these properties by symmetry. We assume support and
mean directly rather than constructing the uniform sphere measure.
-/
namespace OMA.S_mo_428191

open MeasureTheory

theorem main : ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] (μ : Measure E) [IsProbabilityMeasure μ] (hnorm : ∀ᵐ x ∂μ, ‖x‖ = 1) (hmean : (∫ x, x ∂μ) = 0),
    LipschitzWith 1 (fun x : E => x) ∧
    μ {x : E | (1/2 : ℝ) < ‖x - (∫ y, y ∂μ)‖} = 1 := by
  sorry

end OMA.S_mo_428191
