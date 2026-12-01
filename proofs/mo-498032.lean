import OMAStatements.S_mo_498032
import Mathlib
open CategoryTheory Opposite
theorem OMA.solution : type_of% @OMA.S_mo_498032.main := by
  intro B C _ _ ι c F
  refine ⟨{ toFun := fun t => ⟨fun a => t.app (op a.left) a.hom, ?_⟩
            invFun := fun x => { app := fun b => ↾fun h => x.val (CostructuredArrow.mk h)
                                 naturality := ?_ }
            left_inv := ?_
            right_inv := ?_ }⟩
  · intro a b f
    have e := ConcreteCategory.congr_hom (t.naturality f.left.op) b.hom
    change t.app (op a.left) (ι.map f.left ≫ b.hom) = F.map f.left.op (t.app (op b.left) b.hom) at e
    rw [CostructuredArrow.w f] at e
    exact e.symm
  · intro a b f
    ext h
    exact (x.property (CostructuredArrow.homMk f.unop (by rfl) : CostructuredArrow.mk (ι.map f.unop ≫ h) ⟶ CostructuredArrow.mk h)).symm
  · intro t
    rfl
  · intro x
    apply Subtype.ext
    funext a
    cases a with
    | mk l r h => cases r; rfl
