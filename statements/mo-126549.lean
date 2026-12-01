import Mathlib

/-!
Source: https://mathoverflow.net/questions/126549

Can the law of a nonnegative continuous random variable X alone give a bound
tending to zero on the probability that Y belongs to the short interval from a
to a times one plus ε, given X ≤ Y ≤ βX? We encode the law of X by μ and the
joint law by π. Absolute continuity with respect to Lebesgue measure expresses
the existence of the densities in the question. The bound may depend on μ, a,
and β, but must apply to every admissible joint law for sufficiently small
positive ε. The interval probability is the integral of the density of Y.
Pablo Lessa explained the obstruction in a MathOverflow comment.
Credit: @mjkang-estrella
-/

namespace OMA.S_mo_126549

open MeasureTheory Filter Set
open scoped Topology

theorem main : ∀ (μ : Measure ℝ) [IsProbabilityMeasure μ], μ ≪ volume →
    (∀ᵐ x ∂μ, 0 ≤ x) → ∀ a β : ℝ, 0 < a → 1 < β →
    ∃ B : ℝ → ℝ, Tendsto B (𝓝[>] 0) (𝓝 0) ∧
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ (π : Measure (ℝ × ℝ)) [IsProbabilityMeasure π],
        π.fst = μ → π.snd ≪ volume → (∀ᵐ p ∂π, p.1 ≤ p.2 ∧ p.2 ≤ β * p.1) →
        (π.snd (Icc a (a * (1 + ε)))).toReal ≤ B ε := by
  sorry

end OMA.S_mo_126549
