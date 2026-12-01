import Mathlib

/-!
# Sufficient and necessary conditions for decomposing the sum of random variables
[Source](https://mathoverflow.net/questions/377561)
-/

namespace OMA.S_mo_377561

theorem main : ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    [MeasureTheory.IsProbabilityMeasure μ] (n : ℕ) (h α : Fin n → ℝ),
    (∀ i, 0 ≤ h i) → (∑ i, h i = 1) → (∀ i, α i ∈ Set.Ioo 0 1) →
    ∀ (S : Ω → ℝ), Measurable S → (∀ ω, S ω ∈ Set.Icc 0 1) →
    ((∃ X : Fin n → Ω → ℝ,
        (∀ i, Measurable (X i)) ∧
        (∀ i ω, X i ω ∈ Set.Icc 0 1) ∧
        (∀ ω, ∑ i, h i * X i ω = S ω) ∧
        (∀ i, ∫ ω, X i ω ∂μ = α i)) ↔
      (∫ ω, S ω ∂μ = ∑ i, h i * α i) ∧
      (∀ I : Finset (Fin n),
        ∑ i ∈ I, h i * α i ≤ ∫ ω, min (S ω) (∑ i ∈ I, h i) ∂μ)) := by
  sorry

end OMA.S_mo_377561
