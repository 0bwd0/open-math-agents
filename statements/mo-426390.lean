import Mathlib

/-!
# Is there a way to detect instantaneous states of a Feller Process from its infinitesimal generator?
[Source](https://mathoverflow.net/questions/426390)
-/

open Filter Topology
open scoped ENNReal

namespace OMA.S_mo_426390

noncomputable def exitTime {E Ω : Type*} (X : ℝ → Ω → E) (x₀ : E) (ω : Ω) : ℝ≥0∞ :=
  sInf (ENNReal.ofReal '' { t : ℝ | 0 ≤ t ∧ X t ω ≠ x₀ })

def IsGeneratorValue {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (P : ℝ → F →L[ℝ] F) (f g : F) : Prop :=
  Tendsto (fun t : ℝ => t⁻¹ • (P t f - f)) (𝓝[>] 0) (𝓝 g)

theorem main :
    ∀ {E Ω : Type*} [MetricSpace E] [CompactSpace E] [MeasurableSpace E] [BorelSpace E]
      [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ]
      (x₀ : E) (P : ℝ → C(E, ℝ) →L[ℝ] C(E, ℝ)) (X : ℝ → Ω → E),
      (P 0 = ContinuousLinearMap.id ℝ C(E, ℝ)) →
      (∀ s t : ℝ, 0 ≤ s → 0 ≤ t → P (s + t) = (P s).comp (P t)) →
      (∀ t : ℝ, 0 ≤ t → ∀ f : C(E, ℝ), ‖P t f‖ ≤ ‖f‖) →
      (∀ f : C(E, ℝ), Tendsto (fun t : ℝ => P t f) (𝓝[≥] 0) (𝓝 f)) →
      Dense { f : C(E, ℝ) | ∃ g, IsGeneratorValue P f g } →
      (∀ t : ℝ, 0 ≤ t → Measurable (X t)) →
      (∀ᵐ ω ∂μ, X 0 ω = x₀) →
      (∀ ω : Ω, ∀ t : ℝ, 0 ≤ t → ContinuousWithinAt (fun s => X s ω) (Set.Ici t) t) →
      (∀ t : ℝ, 0 ≤ t → ∀ f : C(E, ℝ), ∫ ω, f (X t ω) ∂μ = P t f x₀) →
      (∀ s : ℝ, 0 ≤ s → ∀ I J : Set ℝ,
        I ⊆ Set.Icc 0 s → s ∈ I → I.Countable → J ⊆ Set.Ici 0 → J.Countable →
        μ ({ ω | ∀ u ∈ I, X u ω = x₀ } ∩ { ω | ∀ v ∈ J, X (s + v) ω = x₀ }) =
          μ { ω | ∀ u ∈ I, X u ω = x₀ } * μ { ω | ∀ v ∈ J, X v ω = x₀ }) →
      (μ { ω | exitTime X x₀ ω = 0 } = 1 ↔
        ¬ (∃ C : ℝ, ∀ f g : C(E, ℝ), IsGeneratorValue P f g → |g x₀| ≤ C * ‖f‖)) := by
  sorry

end OMA.S_mo_426390
