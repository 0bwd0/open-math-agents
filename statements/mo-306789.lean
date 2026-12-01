import Mathlib

/-! # Hoeffding's inequality for random vectors
https://mathoverflow.net/questions/306789 -/

namespace OMA.S_mo_306789
open MeasureTheory ProbabilityTheory

theorem main : ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (n d : ℕ) [NeZero n] [NeZero d] (X : Fin n → Ω → Fin d → ℝ)
    (a b ε : ℝ), a < b → 0 < ε → (∀ i, Measurable (X i)) → iIndepFun X P →
    (∀ i, IdentDistrib (X i) (X 0) P P) →
    (∀ i j, ∀ᵐ ω ∂P, X i ω j ∈ Set.Icc a b) →
    P.real {ω | ε ≤ ∑ j : Fin d, |(∑ i : Fin n, X i ω j) / n - ∫ z, X 0 z j ∂P|} ≤
      2 * d * Real.exp (-(2 * n * ε^2) / ((d : ℝ)^2 * (b-a)^2)) := by sorry

end OMA.S_mo_306789
