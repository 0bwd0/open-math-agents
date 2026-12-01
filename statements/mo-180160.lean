import Mathlib

open MeasureTheory

namespace OMA.S_mo_180160

/-- https://mathoverflow.net/questions/180160
For a nonnegative generation size with expected value mⁱ, Markov's
inequality gives P(aᵢ ≥ c mⁱ) ≤ 1/c. For the binomial Galton–Watson
process one has m=np; the expectation identity is an explicit hypothesis
here rather than a formalization of the branching process itself. -/
theorem main : ∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (X : Ω → ℝ) (m c : ℝ) (i : ℕ) (hm : 0 < m) (hc : 0 < c) (hX : 0 ≤ᵐ[μ] X) (hi : Integrable X μ) (hmean : (∫ ω, X ω ∂μ) = m^i),
    μ.real {ω | c * m^i ≤ X ω} ≤ 1 / c := by
  sorry

end OMA.S_mo_180160
