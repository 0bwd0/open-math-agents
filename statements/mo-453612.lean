import Mathlib
/-! # Proving that the functor induced by some inclusion functor has a left adjoint
https://mathoverflow.net/questions/453612 -/
namespace OMA.S_mo_453612
open CategoryTheory CategoryTheory.Limits
universe v u v' u'
variable {A : Type u} [Category.{v} A] [Abelian A]
structure Presentation (B : ObjectProperty A) (X : A) where
  R : B.FullSubcategory
  P : B.FullSubcategory
  d : R ⟶ P
  p : P.obj ⟶ X
  w : d.hom ≫ p = 0
  cok : IsColimit (CokernelCofork.ofπ p w)
def Presented (B : ObjectProperty A) : ObjectProperty A := fun X => Nonempty (Presentation B X)
/-- For Auslander's extension H = LF, the chosen presentation becomes a cokernel in D,
and e identifies its restriction with F. Restriction of transformations is bijective. -/
theorem main : ∀ (B : ObjectProperty A) [HasFiniteBiproducts B.FullSubcategory]
    (_ : ∀ P : B.FullSubcategory, Projective P.obj) (incl : B ≤ Presented B)
    (D : Type u') [Category.{v'} D] [Preadditive D] [HasFiniteBiproducts D] [HasCokernels D]
    (F : B.FullSubcategory ⥤ D) [F.Additive]
    (H G : (Presented B).FullSubcategory ⥤ D) [H.Additive] [G.Additive]
    (e : F ≅ ObjectProperty.ιOfLE incl ⋙ H)
    (s : ∀ X : (Presented B).FullSubcategory, Presentation B X.obj)
    (q : ∀ X, H.map ((ObjectProperty.ιOfLE incl).map (s X).d) ≫
      H.map (ObjectProperty.homMk (X := (ObjectProperty.ιOfLE incl).obj (s X).P) (Y := X) (s X).p) = 0)
    (_ : ∀ X, Nonempty (IsColimit (CokernelCofork.ofπ _ (q X)))),
    Function.Bijective (fun a : H ⟶ G => e.hom ≫ Functor.whiskerLeft (ObjectProperty.ιOfLE incl) a) := by sorry
end OMA.S_mo_453612
