import Mathlib
/-! # When are increasing functions on posets the CDF of a probability measure?
https://mathoverflow.net/questions/470520
-/
namespace OMA.S_mo_470520
open Set MeasureTheory
open scoped ENNReal
noncomputable def residual {P : Type*} [SemilatticeInf P] (f : P → ℝ≥0∞) : P → List P → ℝ≥0∞
  | p, [] => f p
  | p, q :: qs => residual f p qs - residual f (p ⊓ q) qs
noncomputable def atom {P : Type*} [SemilatticeInf P] (f : P → ℝ≥0∞) (p : P) : ℝ≥0∞ :=
  ⨅ qs : List {q : P // q < p}, residual f p (qs.map Subtype.val)
theorem main : ∀ (P : Type*) [SemilatticeInf P] [Countable P] [Nonempty P]
    (f : P → ℝ≥0∞), letI : MeasurableSpace P := MeasurableSpace.generateFrom (Set.range (Set.Iic : P → Set P));
    (∃ μ : Measure P, IsProbabilityMeasure μ ∧ ∀ p, μ (Iic p) = f p) ↔
    (∑' p, atom f p) = 1 ∧ ∀ p, (∑' q : Iic p, atom f q.val) = f p := by sorry
end OMA.S_mo_470520
