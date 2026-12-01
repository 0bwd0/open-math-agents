import Mathlib

/-! # Standard Borel Space
https://mathoverflow.net/questions/69590
-/
namespace OMA.S_mo_69590

open MeasureTheory

abbrev I := Set.Icc (0 : ℝ) 1

/-- A pair of measurable, measure-preserving maps inverse almost everywhere. -/
def ModZeroIso {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) : Prop :=
  ∃ (f : X → Y) (g : Y → X), MeasurePreserving f μ ν ∧ MeasurePreserving g ν μ ∧
    (∀ᵐ x ∂μ, g (f x) = x) ∧ (∀ᵐ y ∂ν, f (g y) = y)

theorem main : ∀ (X : Type) [MeasurableSpace X] [StandardBorelSpace X] [Uncountable X]
    (μ : Measure X), ∃ ν : Measure I, ν ≪ volume ∧ ModZeroIso μ ν := by sorry

end OMA.S_mo_69590
