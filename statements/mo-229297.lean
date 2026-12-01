import Mathlib
/-! # Tail bounds for sums of iid variables divided by a power of n
https://mathoverflow.net/questions/229297
-/
namespace OMA.S_mo_229297
open MeasureTheory ProbabilityTheory
open scoped BigOperators

theorem main : ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (n : ℕ) (hn : 0 < n) (X : Fin n → Ω → ℝ),
    (∀ i, Measurable (X i)) → iIndepFun X μ → (∀ i j, IdentDistrib (X i) (X j) μ μ) →
    ∀ (p : ℕ), 1 ≤ p → (∀ i, Integrable (fun ω => |X i ω| ^ p) μ) →
    ∀ δ t : ℝ, 0 < δ → 0 < t →
    μ.real {ω | t ≤ |(∑ i, X i ω) / (n : ℝ) ^ (1 + δ)|} ≤
      (∫ ω, |X ⟨0, hn⟩ ω| ^ p ∂μ) / (t * (n : ℝ) ^ δ) ^ p := by sorry
end OMA.S_mo_229297
