import Mathlib
/-! # Continuity of the conditional expectation
https://mathoverflow.net/questions/292846 -/
namespace OMA.S_mo_292846
open MeasureTheory ProbabilityTheory
open scoped ENNReal
 theorem main : ∀ {Ω X Y : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [CompleteSpace Y] [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y]
    (P : Measure Ω) [IsProbabilityMeasure P] (U : Ω → X) (V : Ω → Y) (hV : Measurable V),
    Integrable U P → Measurable U → ∀ (μ : Measure X) [IsProbabilityMeasure μ] (p : Y → X → ℝ),
    (∀ y, Measurable (p y)) → (∀ y x, 0 ≤ p y x) →
    (∀ᵐ y ∂P.map V, condDistrib U V P y = μ.withDensity (fun x => ENNReal.ofReal (p y x))) →
    (∀ᵐ x ∂μ, Continuous (fun y => p y x)) →
    (∃ b : X → ℝ, Integrable b μ ∧ ∀ y, ∀ᵐ x ∂μ, p y x * ‖x‖ ≤ b x) →
    ∃ m : Y → X, Continuous m ∧ (fun ω => m (V ω)) =ᵐ[P] P[U | MeasurableSpace.comap V ‹MeasurableSpace Y›] := by sorry
end OMA.S_mo_292846
