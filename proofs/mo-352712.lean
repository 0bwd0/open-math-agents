import OMAStatements.S_mo_352712
import Mathlib
open CategoryTheory CategoryTheory.Limits
open scoped Bicategory
open OMA.S_mo_352712
theorem OMA.solution : type_of% @OMA.S_mo_352712.main := by
  intro C D _ _ F G a b
  let e :
      Limits.equalizer (TypeCat.ofHom (left a b)) (TypeCat.ofHom (right a b)) ≃
        {m : Families a b // left a b m = right a b m} :=
    (Types.equalizerIso (TypeCat.ofHom (left a b)) (TypeCat.ofHom (right a b))).toEquiv
  let q : Pseudofunctor.StrongTrans.Modification a b ≃
      {m : Families a b // left a b m = right a b m} :=
    { toFun := fun z => ⟨z.app, by
          funext X Y f
          exact z.naturality f⟩
      invFun := fun z => Pseudofunctor.StrongTrans.Modification.mk z.1 (by
          intro X Y f
          exact congrArg (fun (k : Squares a b) => k X Y f) z.2)
      left_inv := by
        intro z
        apply Pseudofunctor.StrongTrans.Modification.ext
        rfl
      right_inv := by
        intro z
        apply Subtype.ext
        rfl }
  exact ⟨q.trans e.symm⟩
