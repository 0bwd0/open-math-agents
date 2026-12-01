import Mathlib

/-!
# What algebraic structure is suitable for representing self-referential data types?
[Source](https://mathoverflow.net/questions/122378)
-/

namespace OMA.S_mo_122378

open CategoryTheory

/-- The polynomial endofunctor `X ↦ R × X × X` on `Type` corresponding to the self-referential
automatic-differentiation data type `adouble2 { data : R; value : adouble2; derivative : adouble2 }`. -/
def adoubleFunctor (R : Type) : Type ⥤ Type where
  obj X := R × X × X
  map f := TypeCat.ofHom fun p => (p.1, f p.2.1, f p.2.2)
  map_id _ := by
    rfl
  map_comp _ _ := by
    rfl

theorem main :
    ∀ (R : Type) [CommRing R],
      ∃ (A : Endofunctor.Coalgebra (adoubleFunctor R)),
        Nonempty (Limits.IsTerminal A) ∧
        IsIso A.str ∧
        ∃ (_ : CommRing A.V),
          let data : A.V → R := fun x => (A.str x).1
          let val : A.V → A.V := fun x => (A.str x).2.1
          let deriv : A.V → A.V := fun x => (A.str x).2.2
          (∀ x y : A.V,
            data (x + y) = data x + data y ∧
            val (x + y) = val x + val y ∧
            deriv (x + y) = deriv x + deriv y) ∧
          (∀ x y : A.V,
            data (x * y) = data x * data y ∧
            val (x * y) = val x * val y ∧
            deriv (x * y) = deriv x * val y + val x * deriv y) ∧
          (data 0 = 0 ∧ val 0 = 0 ∧ deriv 0 = 0) ∧
          (data 1 = 1 ∧ val 1 = 1 ∧ deriv 1 = 0) := by
  sorry

end OMA.S_mo_122378
