import Mathlib
/-! # Continuity with respect to weak-star topology
https://mathoverflow.net/questions/187032

Use the finite signed measure model of the space of cadlag BV paths. -/
namespace OMA.S_mo_187032
open MeasureTheory Set Filter Topology
abbrev I := ↥unitInterval
abbrev V := SignedMeasure I
noncomputable def path (v : V) (t : I) : ℝ := v (Iic t)
noncomputable def test (v : V) (f : C(I, ℝ)) : ℝ :=
  (∫ x, f x ∂v.toJordanDecomposition.posPart) - ∫ x, f x ∂v.toJordanDecomposition.negPart
noncomputable def weakStar : TopologicalSpace V := TopologicalSpace.induced
  (fun v : V => fun f : C(I, ℝ) => test v f) inferInstance
/-- A finite cover by closed intervals of affinity. -/
def admissible (g : C(I,I)) : Prop := Monotone g ∧ g 0 = 0 ∧ g 1 = 1 ∧
  ∃ s : Finset (I × I), ∀ t : I, ∃ p ∈ s, t ∈ Icc p.1 p.2 ∧
    ∃ a b : ℝ, ∀ u ∈ Icc p.1 p.2, (g u : ℝ) = a * (u : ℝ) + b

theorem main : ∃ ξ : V → ℝ,
    (∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ g : C(I,I), admissible g →
      (∀ t : I, |(g t : ℝ) - (t : ℝ)| ≤ δ) → ∀ v w : V,
      path w = path v ∘ g → |ξ v - ξ w| ≤ ε) ∧
    ¬ @Continuous V ℝ weakStar _ ξ := by sorry
end OMA.S_mo_187032
