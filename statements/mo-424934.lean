import Mathlib
/-! # Conditions for equivalence of RKHS norm and L²(P) norm
https://mathoverflow.net/questions/424934

Use the canonical feature-vector presentation: `k x` is the kernel section at `x`,
`K x y = inner ℝ (k y) (k x)`, and `f(x) = inner ℝ f (k x)`. The adjoint of the
inclusion `J` is the integral operator from L² to the RKHS.
-/
namespace OMA.S_mo_424934
open MeasureTheory
open scoped ENNReal
theorem main : ∀ {X H : Type*} [MeasurableSpace X] (P : Measure X) [IsProbabilityMeasure P]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (k : X → H) (_ : (Submodule.span ℝ (Set.range k)).topologicalClosure = ⊤)
    (J : H →L[ℝ] Lp ℝ 2 P) (_ : ∀ f, ∀ᵐ x ∂P, J f x = inner ℝ f (k x))
    (_ : IsCompactOperator (ContinuousLinearMap.adjoint J)),
    (∃ C : ℝ, 0 < C ∧ ∀ f, ‖f‖ ≤ C * ‖J f‖) ↔
      Function.Injective J ∧ FiniteDimensional ℝ H := by sorry
end OMA.S_mo_424934
