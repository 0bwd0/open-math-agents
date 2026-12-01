import OMAStatements.S_mo_441614
import Mathlib

open CategoryTheory CategoryTheory.Idempotents

theorem OMA.solution : type_of% @OMA.S_mo_441614.main := by
  intro C inst
  refine ⟨⟨?_⟩, inferInstance⟩
  intro F p hp
  have idem (X : Cᵒᵖ) (x : F.obj X) : p.app X (p.app X x) = p.app X x :=
    ConcreteCategory.congr_hom (NatTrans.congr_app hp X) x
  have nat {X Y : Cᵒᵖ} (f : X ⟶ Y) (x : F.obj X) :
      p.app Y (F.map f x) = F.map f (p.app X x) :=
    ConcreteCategory.congr_hom (p.naturality f) x
  let G : Cᵒᵖ ⥤ _ := {
    obj := fun X => {x : F.obj X // p.app X x = x}
    map := fun f => TypeCat.ofHom fun x => ⟨F.map f x.val, (nat f x.val).trans (congrArg (F.map f ·) x.property)⟩
    map_id := by intro X; ext x; exact ConcreteCategory.congr_hom (F.map_id X) x.val
    map_comp := by intro X Y Z f g; ext x; exact ConcreteCategory.congr_hom (F.map_comp f g) x.val }
  let i : G ⟶ F := { app := fun X => TypeCat.ofHom (fun x => x.val) }
  let e : F ⟶ G := {
    app := fun X => TypeCat.ofHom (fun x => ⟨p.app X x, idem X x⟩)
    naturality := by intro X Y f; ext x; exact nat f x }
  refine ⟨G, i, e, ?_, ?_⟩
  · ext X x; exact x.property
  · rfl
