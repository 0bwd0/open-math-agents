import Mathlib
/-! # Two questions on Nagata's counterexample: polynomial and rational generators
https://mathoverflow.net/questions/116433
-/
namespace OMA.S_mo_116433
open IntermediateField
/-- The last thirteen entries of a family of sixteen. -/
def tailSet {A : Type*} (x : Fin 16 → A) : Set A := x '' {i | 3 ≤ i.val}
/-- Polynomial expressions in a family of elements. -/
def PolyExpr (k : Type*) [Field k] {A : Type*} [Field A] [Algebra k A] {ι : Type*}
    (x : ι → A) (a : A) : Prop := ∃ p : MvPolynomial ι k, MvPolynomial.aeval x p = a
/-- Quotients of polynomial expressions, with defined denominator. -/
def RatExpr (k : Type*) [Field k] {A : Type*} [Field A] [Algebra k A] {ι : Type*}
    (x : ι → A) (a : A) : Prop := ∃ b c : A, PolyExpr k x b ∧ PolyExpr k x c ∧ c ≠ 0 ∧ b / c = a

theorem main : ∀ (k K : Type*) [Field k] [Field K] [Algebra k K],
    (∀ (x t : Fin 16 → K) (y : Fin 3 → K), (∀ i, t i ≠ 0) →
      let v := fun i : Fin 16 => ∏ j ∈ Finset.univ.erase i, t j
      let w := fun i => v i * x i
      Algebra.adjoin k (Set.range w) = Algebra.adjoin k (Set.range y ∪ tailSet w) →
      IntermediateField.adjoin k (Set.range x ∪ Set.range t) =
        IntermediateField.adjoin k ((Set.range y ∪ tailSet x) ∪ Set.range t)) ∧
    (∀ (r s : ℕ) (f : Fin r → K) (g : Fin s → K),
      (Algebra.adjoin k (Set.range f) = Algebra.adjoin k (Set.range g) ↔
        (∀ i, PolyExpr k g (f i)) ∧ (∀ j, PolyExpr k f (g j))) ∧
      (IntermediateField.adjoin k (Set.range f) = IntermediateField.adjoin k (Set.range g) ↔
        (∀ i, RatExpr k g (f i)) ∧ (∀ j, RatExpr k f (g j)))) := by sorry
end OMA.S_mo_116433
