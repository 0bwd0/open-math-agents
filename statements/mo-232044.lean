import Mathlib
/-! # A Hom-group obstruction for a prescribed quasi-isomorphism
https://mathoverflow.net/questions/232044

We express the obstruction using the Hom groups in the homotopy category: a prescribed map is a chain homotopy equivalence exactly when postcomposition by it is injective on maps out of the source and surjective on maps out of the target.
-/
namespace OMA.S_mo_232044
open CategoryTheory
universe u
variable {R : Type u} [Ring R]
abbrev Ch (R : Type u) [Ring R] := ChainComplex (ModuleCat.{u} R) ℤ
abbrev Q (R : Type u) [Ring R] := HomotopyCategory.quotient (ModuleCat.{u} R) (ComplexShape.down ℤ)
def post (T : Ch R) {C D : Ch R} (f : C ⟶ D) : ((Q R).obj T ⟶ (Q R).obj C) →+ ((Q R).obj T ⟶ (Q R).obj D) where
  toFun a := a ≫ (Q R).map f
  map_zero' := by simp
  map_add' := by intro a b; simp
theorem main : ∀ (C D : Ch R) (f : C ⟶ D) (_ : QuasiIso f),
    (∃ e : HomotopyEquiv C D, e.hom = f) ↔ (post C f).ker = ⊥ ∧ (post D f).range = ⊤ := by sorry
end OMA.S_mo_232044
