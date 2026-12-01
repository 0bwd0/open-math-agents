import Mathlib

/-!
# MathOverflow 141140

Source: https://mathoverflow.net/questions/141140

For any finite nonempty list of compact Hausdorff spaces, the question asks whether the
continuous functions of bounded finite-restriction Varopoulos norm are exactly
the functions with an absolutely summable expansion into products of continuous
factors.

A family indexed by Fin n represents the spaces, with the dependent product
representing their Cartesian product. The continuous-factor expansion is
summable in the sum of products of supremum norms. For bounded finite-restriction
norm we use the equivalent integral description in the question, integrating
products of uniformly bounded factors with each point evaluation measurable.
The parameter measure is normalized to be a probability measure.

MathOverflow status: Alexander Shamov gave a negative answer citing Graham.
Credit: @mjkang-estrella
-/

namespace OMA.S_mo_141140

open MeasureTheory
open scoped BigOperators

/-- An absolutely summable representation by products of continuous factors. -/
def continuousExpansion {n : ℕ} (X : Fin n → Type)
    [∀ i, TopologicalSpace (X i)] [∀ i, CompactSpace (X i)]
    (f : ((i : Fin n) → X i) → ℂ) : Prop :=
  ∃ a : ℕ → (i : Fin n) → C(X i, ℂ),
    Summable (fun k => ∏ i, ‖a k i‖) ∧
      ∀ x, HasSum (fun k => ∏ i, a k i (x i)) (f x)

/-- An integral of products of bounded factors, with measurable parameter evaluations. -/
def boundedProductIntegral {n : ℕ} (X : Fin n → Type) (f : ((i : Fin n) → X i) → ℂ) : Prop :=
  ∃ (Ω : Type) (m : MeasurableSpace Ω),
    letI := m
    ∃ (μ : Measure Ω) (a : (i : Fin n) → X i → Ω → ℂ) (C : Fin n → ℝ),
      IsProbabilityMeasure μ ∧ (∀ i x, Measurable (a i x)) ∧
        (∀ i x ω, ‖a i x ω‖ ≤ C i) ∧
          ∀ x, f x = ∫ ω, ∏ i, a i (x i) ω ∂μ

theorem main : ∀ (n : ℕ), 0 < n → ∀ (X : Fin n → Type)
    [∀ i, TopologicalSpace (X i)] [∀ i, CompactSpace (X i)] [∀ i, T2Space (X i)]
    (f : ((i : Fin n) → X i) → ℂ),
    continuousExpansion X f ↔ Continuous f ∧ boundedProductIntegral X f := by
  sorry

end OMA.S_mo_141140
