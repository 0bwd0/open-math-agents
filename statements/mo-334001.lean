import Mathlib

/-!
# MathOverflow 334001, Question 1

Source: https://mathoverflow.net/questions/334001

For a fixed finite-dimensional unital algebra B over a field k, the question asks whether
one can assign a nondegenerate linear functional to every form of B over every extension
K of k, compatibly with algebra homomorphisms and with extension of scalars.

An algebra over K is a form when it becomes isomorphic to B after both are extended to
the algebraic closure of K. Tensor products place the scalar extension on the left.
A morphism of extensions is an algebra homomorphism over k. The family is defined on
all finite-dimensional algebras, with the conditions imposed only on forms. A family
given just on forms extends by the zero functional on the other algebras.
Nondegeneracy uses the stated test with x on the left of the product x * a.

MathOverflow status: Question 1 had no posted answer.
Credit: @mjkang-estrella
-/

namespace OMA.S_mo_334001

open scoped TensorProduct

universe u

/-- Base change of A and B to the same algebraic closure gives isomorphic algebras. -/
def IsForm (k : Type u) [Field k] (B : Type u) [Ring B] [Algebra k B]
    (K : Type u) [Field K] [Algebra k K] (A : Type u) [Ring A] [Algebra K A] : Prop :=
  letI : Algebra k (AlgebraicClosure K) :=
    Algebra.compHom (AlgebraicClosure K) (algebraMap k K)
  Nonempty ((AlgebraicClosure K ⊗[K] A) ≃ₐ[AlgebraicClosure K]
    (AlgebraicClosure K ⊗[k] B))

/-- Linear functionals indexed by the field extension and finite-dimensional algebra. -/
def FunctionalFamily (k : Type u) [Field k] :=
  ∀ (K : Type u) [Field K] [Algebra k K]
    (A : Type u) [Ring A] [Algebra K A] [FiniteDimensional K A], A →ₗ[K] K

theorem main :
    ∀ (k : Type u) [Field k] (B : Type u) [Ring B] [Algebra k B] [FiniteDimensional k B],
      ∃ s : FunctionalFamily k,
        (∀ (K : Type u) [Field K] [Algebra k K]
            (A C : Type u) [Ring A] [Ring C] [Algebra K A] [Algebra K C]
            [FiniteDimensional K A] [FiniteDimensional K C],
          IsForm k B K A → IsForm k B K C →
          ∀ (φ : A →ₐ[K] C) (a : A), s K A a = s K C (φ a)) ∧
        (∀ (K L : Type u) [Field K] [Field L] [Algebra k K] [Algebra k L]
            (f : K →ₐ[k] L) (A : Type u) [Ring A] [Algebra K A] [FiniteDimensional K A],
          IsForm k B K A →
          letI : Algebra K L := f.toRingHom.toAlgebra
          ∀ a : A, s L (L ⊗[K] A) ((1 : L) ⊗ₜ[K] a) = f (s K A a)) ∧
        (∀ (K : Type u) [Field K] [Algebra k K]
            (A : Type u) [Ring A] [Algebra K A] [FiniteDimensional K A],
          IsForm k B K A →
          ∀ x : A, (∀ a : A, s K A (x * a) = 0) → x = 0) := by
  sorry

end OMA.S_mo_334001
