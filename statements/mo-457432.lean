import Mathlib
/-! # Product of marginals absolutely continuous with respect to a Borel probability measure
https://mathoverflow.net/questions/457432
-/
namespace OMA.S_mo_457432
open MeasureTheory Set
abbrev E (k : ℕ) := EuclideanSpace ℝ (Fin k)
/-- A slice criterion when just the first marginal has countable support. -/
theorem main : ∀ (m n : ℕ) (_ : 0 < m) (_ : 0 < n) (μ : Measure (E m × E n)) [IsProbabilityMeasure μ]
    (S : Set (E m)), S.Countable → (μ.map Prod.fst) Sᶜ = 0 →
    ((μ.map Prod.fst).prod (μ.map Prod.snd) ≪ μ ↔
      ∀ x ∈ S, (μ.map Prod.fst) {x} ≠ 0 → ∀ B : Set (E n), MeasurableSet B →
        μ (({x} : Set (E m)) ×ˢ B) = 0 → (μ.map Prod.snd) B = 0) := by sorry
end OMA.S_mo_457432
