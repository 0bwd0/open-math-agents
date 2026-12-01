import Mathlib
/-! # Wasserstein distance and Monge-Kantorovich-Rubinstein duality
https://mathoverflow.net/questions/386490 -/
namespace OMA.S_mo_386490
open MeasureTheory
open scoped ENNReal
noncomputable def transportPower {X : Type*} [MetricSpace X] [MeasurableSpace X]
    (p : ℝ) (μ ν : Measure X) : ℝ≥0∞ :=
  ⨅ γ : {γ : Measure (X × X) // γ.map Prod.fst = μ ∧ γ.map Prod.snd = ν},
    ∫⁻ z, ENNReal.ofReal (dist z.1 z.2 ^ p) ∂γ.val
noncomputable def holderDual {X : Type*} [MetricSpace X] [MeasurableSpace X]
    (p : ℝ) (μ ν : Measure X) : ℝ≥0∞ :=
  ⨆ f : {f : X → ℝ // ∀ x y, |f x - f y| ≤ dist x y ^ (1 / p)},
    ENNReal.ofReal ((∫ x, f.val x ∂μ) - (∫ x, f.val x ∂ν))
theorem main : ∀ (X : Type) [MetricSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    (p : ℝ), 1 < p → ∀ (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν],
    (∃ o : X, Integrable (fun x => dist x o ^ p) μ ∧ Integrable (fun x => dist x o ^ p) ν) →
    holderDual p μ ν ≤ transportPower p μ ν := by sorry
end OMA.S_mo_386490
