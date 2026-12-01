import Mathlib
/-! # Parametrized initial algebras - are these definitions equivalent?
https://mathoverflow.net/questions/512584 -/
namespace OMA.S_mo_512584
open CategoryTheory
universe u v w z
variable {A : Type u} {C : Type v} [Category.{w} A] [Category.{z} C]

def liftObj (F : A × C ⥤ C) (G : A ⥤ C) : A ⥤ C :=
  (𝟭 A).prod' G ⋙ F

def GlobalInitial (F : A × C ⥤ C) (G : A ⥤ C) (s : liftObj F G ⟶ G) : Prop :=
  ∀ (H : A ⥤ C) (t : liftObj F H ⟶ H), ∃! f : G ⟶ H, ∀ a : A,
    s.app a ≫ f.app a = F.map (Prod.mkHom (𝟙 a) (f.app a)) ≫ t.app a

def PointInitial (F : A × C ⥤ C) (a : A) (X : C) (s : F.obj (a,X) ⟶ X) : Prop :=
  ∀ (Y : C) (t : F.obj (a,Y) ⟶ Y), ∃! f : X ⟶ Y,
    s ≫ f = F.map (Prod.mkHom (𝟙 a) f) ≫ t

theorem main : ∀ (A C : Type) [SmallCategory A] [SmallCategory C]
    (F : A × C ⥤ C) (G : A ⥤ C) (s : liftObj F G ⟶ G), GlobalInitial F G s →
    ∀ a : A, PointInitial F a (G.obj a) (s.app a) := by sorry
end OMA.S_mo_512584
