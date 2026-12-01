import Mathlib
/-! # A possible invariant associated to a compact group
https://mathoverflow.net/questions/441049 -/
namespace OMA.S_mo_441049
open MeasureTheory
abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)
theorem main : ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [Measure.IsHaarMeasure μ] [IsProbabilityMeasure μ], ∃ n : ℕ, 0 < n ∧ ∃ _ : MulAction G (E n), ContinuousSMul G (E n) ∧ FaithfulSMul G (E n) ∧ (∀ g : G, Isometry (fun x : E n => g • x)) ∧ ∃ p : MvPolynomial (Fin n) ℝ, ¬ Irreducible p ∧ ∀ x : E n, MvPolynomial.eval (fun i => x i) p = ∫ g, inner ℝ x (g • x) ∂μ := by sorry
end OMA.S_mo_441049
