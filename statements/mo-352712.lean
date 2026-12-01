import Mathlib
/-! # Describing modifications using limits
https://mathoverflow.net/questions/352712 -/
namespace OMA.S_mo_352712
open CategoryTheory CategoryTheory.Limits
open scoped Bicategory
universe u
variable {C D : Type u} [Bicategory.{u,u} C] [Bicategory.{u,u} D]
variable {F G : Pseudofunctor C D}
abbrev Families (a b : Pseudofunctor.StrongTrans F G) := ∀ X, a.app X ⟶ b.app X
abbrev Squares (a b : Pseudofunctor.StrongTrans F G) :=
  ∀ (X Y : C) (f : X ⟶ Y), F.map f ≫ a.app Y ⟶ b.app X ≫ G.map f
def left (a b : Pseudofunctor.StrongTrans F G) : Families a b → Squares a b :=
  fun m _ Y f => (Bicategory.whiskerLeft (F.map f) (m Y)) ≫ (b.naturality f).hom
def right (a b : Pseudofunctor.StrongTrans F G) : Families a b → Squares a b :=
  fun m X _ f => (a.naturality f).hom ≫ (Bicategory.whiskerRight (m X) (G.map f))
theorem main : ∀ (a b : Pseudofunctor.StrongTrans F G),
    Nonempty (Pseudofunctor.StrongTrans.Modification a b ≃
      Limits.equalizer (TypeCat.ofHom (left a b)) (TypeCat.ofHom (right a b))) := by sorry
end OMA.S_mo_352712
