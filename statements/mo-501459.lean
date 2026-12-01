import Mathlib
/-! # Nemytskii operator on L² space
https://mathoverflow.net/questions/501459

We use an arbitrary finite nonzero spatial measure, in particular Lebesgue
measure restricted to a nonempty bounded open domain.
-/
namespace OMA.S_mo_501459
open MeasureTheory
open scoped BoundedContinuousFunction
abbrev BC := ℝ →ᵇ ℝ
abbrev X {A : Type*} [MeasurableSpace A] (ν : Measure A) := Lp ℝ 2 ν

theorem main : ∀ {A Ω : Type*} [MeasurableSpace A] [MeasurableSpace Ω]
    (ν : Measure A) [IsFiniteMeasure ν] [NeZero ν] (μ : Measure Ω) [NeZero μ],
    (∃ T : BC → X ν → X ν,
      (∀ g u, ∀ᵐ x ∂ν, T g u x = g (u x)) ∧
      (∀ (f : Ω → BC), AEStronglyMeasurable f μ → ∀ u,
        AEStronglyMeasurable (fun ω => T (f ω) u) μ) ∧
      (∃ f : Ω → BC, AEStronglyMeasurable f μ ∧
        (∀ᵐ ω ∂μ, LipschitzWith 1 (T (f ω))) ∧
        ¬ ∃ a b : Ω → ℝ, ∀ᵐ ω ∂μ, ∀ u : X ν,
          ∀ᵐ x ∂ν, T (f ω) u x = a ω + b ω * u x)) := by sorry
end OMA.S_mo_501459
