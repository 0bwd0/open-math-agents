import Mathlib

/-! # Construction of a random variable
https://mathoverflow.net/questions/237367
-/
namespace OMA.S_mo_237367
open MeasureTheory ProbabilityTheory Set
open scoped NNReal

noncomputable def shift {Ω : Type*} (θ : ℝ≥0 → Ω → Ω) (s : ℝ≥0) (p : Ω × ℝ≥0) : Ω × ℝ≥0 :=
  (θ s p.1, p.2 - s)

theorem main : ∃ ν : Measure ℝ≥0, IsProbabilityMeasure ν ∧
    ∀ (Ω S : Type*) [MeasurableSpace Ω] [MeasurableSpace S]
      (P : S → Measure Ω) [∀ x, IsProbabilityMeasure (P x)]
      (X : ℝ≥0 → Ω → S) (_ : ∀ t, Measurable (X t)) (θ : ℝ≥0 → Ω → Ω),
    ∃ Z : Ω × ℝ≥0 → ℝ≥0, Measurable Z ∧
      (∀ x (a : ℝ≥0), ((P x).prod ν) {p | a < Z p} = ENNReal.ofReal (Real.exp (-(a : ℝ)))) ∧
      (∀ x, IndepFun (fun p : Ω × ℝ≥0 => fun t => X t p.1) Z ((P x).prod ν)) ∧
      (∀ s p, Z (shift θ s p) = Z p - s) := by sorry
end OMA.S_mo_237367
