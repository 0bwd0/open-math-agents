import Mathlib

/-! # How to go from primitive idempotents in End_A(M) to primitive idempotents in A?
https://mathoverflow.net/questions/419963
-/
namespace OMA.S_mo_419963

/-- Minimal nonzero idempotent in the usual order on idempotents. -/
def Primitive {R : Type*} [Ring R] (p : R) : Prop :=
  p ≠ 0 ∧ p*p = p ∧ ∀ q : R, q*q = q → p*q = q → q*p = q → q = 0 ∨ q = p

/-- Counterexamples exist even over arbitrarily large finite fields. The summands
are given by the images of the complete primitive projections. -/
theorem main : ∀ (K : Type) [Field K] [Finite K], ∃ (A : Type) (_ : Ring A)
    (_ : Algebra K A) (_ : FiniteDimensional K A) (M : Submodule A A),
    Module.Finite A M ∧ ∃ p : Fin 2 → Module.End A M,
    (∀ i, Primitive (p i)) ∧ Function.Injective p ∧
    (∀ i j, i ≠ j → p i * p j = 0) ∧ (∑ i, p i) = 1 ∧
    ¬ ∃ e : Fin 2 → A, (∀ i, Primitive (e i)) ∧ Function.Injective e ∧
      (∀ i j, i ≠ j → e i * e j = 0) ∧
      ∀ i, (fun m : M => (m : A) * e i) '' Set.univ =
        Set.range (fun m : M => ((p i m : M) : A)) := by sorry
end OMA.S_mo_419963
