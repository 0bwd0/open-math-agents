import Mathlib

open MeasureTheory

namespace OMA.S_mo_461957

/-- https://mathoverflow.net/questions/461957
For rotations of the unit circle, the Euclidean chord displacement is
constant: at every point it equals |u−1|. Consequently, with normalized
circle measure its squared L² displacement equals this same constant
squared, giving the exact C⁰/L² comparison for rotations. The theorem is
stated for any probability measure supported on the circle and makes no
claim about Cᵏ norms on a general manifold. -/
theorem main : ∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (x : Ω → ℂ) (u : ℂ) (hx : ∀ᵐ ω ∂μ, ‖x ω‖ = 1),
    (∀ᵐ ω ∂μ, ‖u * x ω - x ω‖ = ‖u-1‖) ∧
    (∫ ω, ‖u * x ω - x ω‖^2 ∂μ) = ‖u-1‖^2 := by
  sorry

end OMA.S_mo_461957
