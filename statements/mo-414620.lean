import Mathlib

/-! # Exponential families closed under affine transformations
Source: https://mathoverflow.net/questions/414620

In positive dimension no such family is closed under *all* affine maps.
We state the condition on laws directly, using pushforward of measures.
-/
namespace OMA.S_mo_414620
open MeasureTheory
abbrev Space (k : ℕ) := Fin (k+1) → ℝ

def family {k n : ℕ} (μ : Measure (Space k)) (φ : Fin n → Space k → ℝ)
    (U : Set (Fin n → ℝ)) : Set (Measure (Space k)) :=
  {ν | IsProbabilityMeasure ν ∧ ∃ (C : ℝ), 0 < C ∧ ∃ x ∈ U,
    ν = μ.withDensity (fun z => ENNReal.ofReal (C * Real.exp (-(∑ i, x i * φ i z))))}

theorem main : ∀ {k n : ℕ} (μ : Measure (Space k)) [IsProbabilityMeasure μ]
    (φ : Fin n → Space k → ℝ) (_ : ∀ i, Measurable (φ i))
    (U : Set (Fin n → ℝ)) (_ : IsOpen U) (_ : Convex ℝ U) (_ : 0 ∈ U),
    ¬ (∀ ν ∈ family μ φ U, ∀ T : Space k →ᵃ[ℝ] Space k, ν.map T ∈ family μ φ U) := by sorry
end OMA.S_mo_414620
