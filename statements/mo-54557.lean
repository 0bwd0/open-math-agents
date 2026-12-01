import Mathlib

/-!
# Optimal weighted Poincaré coefficient on the real line

Source: Alekk, https://mathoverflow.net/questions/54557 (CC BY-SA 4.0).
Formalization: @thomasharvey94.

Germain and Swan, Theorem 2.4, https://arxiv.org/abs/2112.02638, give the
inverse Stein coefficient for a monotone primitive. Ernst, Reinert and Swan,
Theorem 3.5 and Corollary 3.7, https://arxiv.org/abs/1906.08372, give the
underlying covariance inequality. In the question the energy coefficient is
the square of the weight. We assume a continuous positive h with a square
integrable primitive G, and use continuously differentiable square integrable
test functions. Extended nonnegative integrals permit infinite test energy.
-/
namespace OMA.S_mo_54557
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal

noncomputable def optimizer (μ : Measure ℝ) (ρ G h : ℝ → ℝ) (t : ℝ) : ℝ :=
  Real.sqrt ((∫ x in Ici t, (G x - ∫ y, G y ∂μ) ∂μ) / (h t * ρ t))

noncomputable def energy (μ : Measure ℝ) (w u : ℝ → ℝ) : ℝ≥0∞ :=
  ∫⁻ t, ENNReal.ofReal ((w t)^2) * ENNReal.ofReal ((u t)^2) ∂μ

def validWeight (μ : Measure ℝ) (w : ℝ → ℝ) : Prop :=
  ∀ (f u : ℝ → ℝ), Continuous u → (∀ t, HasDerivAt f (u t) t) → MemLp f 2 μ →
    ENNReal.ofReal (variance f μ) ≤ energy μ w u

theorem main : ∀ (μ : Measure ℝ) [IsProbabilityMeasure μ] (ρ G h : ℝ → ℝ),
    Measurable ρ → (∀ t, 0 < ρ t) → μ = volume.withDensity (fun t => ENNReal.ofReal (ρ t)) →
    Continuous h → (∀ t, 0 < h t) → (∀ t, HasDerivAt G (h t) t) → MemLp G 2 μ →
    let w := optimizer μ ρ G h
    Measurable w ∧ (∀ t, 0 ≤ w t) ∧ validWeight μ w ∧ energy μ w h = ENNReal.ofReal (variance G μ) ∧
      ∀ v : ℝ → ℝ, validWeight μ v → energy μ w h ≤ energy μ v h := by
  sorry

end OMA.S_mo_54557
