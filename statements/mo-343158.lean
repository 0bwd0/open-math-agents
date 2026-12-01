import Mathlib

/-! Writing canonically a transitive action as quotient of a simply transitive action
https://mathoverflow.net/questions/343158 -/
namespace OMA.S_mo_343158

structure Act where
  G : Type
  Y : Type
  grp : Group G
  act : @MulAction G Y grp.toMonoid
  fg : Finite G
  fy : Finite Y
  ne : Nonempty Y
  transitive : ∀ x y : Y, ∃ g : G, @SMul.smul G Y act.toSMul g x = y

instance (A : Act) : Group A.G := A.grp
instance (A : Act) : MulAction A.G A.Y := A.act

structure Hom (A B : Act) where
  groupMap : A.G →* B.G
  pointMap : A.Y → B.Y
  equivariant : ∀ g x, pointMap (g • x) = groupMap g • pointMap x

def ident (A : Act) : Hom A A := ⟨MonoidHom.id _, id, fun _ _ => rfl⟩
def comp {A B C : Act} (g : Hom B C) (f : Hom A B) : Hom A C :=
  ⟨g.groupMap.comp f.groupMap, g.pointMap ∘ f.pointMap, fun h x => by simp [f.equivariant, g.equivariant]⟩

theorem main : ∃ (D : Act → Act) (q : ∀ A, Hom (D A) A)
    (L : ∀ {A B}, Hom A B → Hom (D A) (D B)),
    (∀ A, (∀ x y : (D A).Y, ∃! g : (D A).G, g • x = y) ∧
      Function.Surjective (q A).pointMap ∧ Function.Surjective (q A).groupMap) ∧
    (∀ A, L (ident A) = ident (D A)) ∧
    (∀ {A B C} (g : Hom B C) (f : Hom A B), L (comp g f) = comp (L g) (L f)) ∧
    (∀ {A B} (f : Hom A B), comp (q B) (L f) = comp f (q A)) := by sorry
end OMA.S_mo_343158
