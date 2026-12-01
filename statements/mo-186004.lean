import Mathlib

open MeasureTheory

namespace OMA.S_mo_186004

/-- https://mathoverflow.net/questions/186004
For the point-subspace case, let Z be the squared norm after orthogonal
projection of a unit vector. If Z≤1 almost surely and E[Z]=1−δ, then
P(Z≤ε²)≤δ/(1−ε²) for 0≤ε<1. For a uniformly random codimension-k
projection the usual isotropy computation gives δ=k/n; that computation
is an explicit input here and is not formalized in this theorem. -/
theorem main : ∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (Z : Ω → ℝ) (δ ε : ℝ) (hI : Integrable Z μ) (hZ : ∀ᵐ ω ∂μ, Z ω ≤ 1) (hmean : (∫ ω, Z ω ∂μ) = 1-δ) (hε0 : 0 ≤ ε) (hε1 : ε < 1),
    μ.real {ω | Z ω ≤ ε^2} ≤ δ / (1-ε^2) := by
  sorry

end OMA.S_mo_186004
