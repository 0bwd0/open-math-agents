import Mathlib
/-! # An elegant formulation for typed sets
https://mathoverflow.net/questions/34750
-/
namespace OMA.S_mo_34750
open CategoryTheory CategoryTheory.Limits
universe u v w
structure TSet (T : Type v) where
  carrier : Type u
  tag : carrier → T
structure Arrow {T : Type v} [PartialOrder T] (X Y : TSet.{u} T) where
  fn : X.carrier → Y.carrier
  monoTag : ∀ x, X.tag x ≤ Y.tag (fn x)
instance {T : Type v} [PartialOrder T] : Category (TSet.{u} T) where
  Hom := Arrow
  id _ := ⟨id, fun _ => le_rfl⟩
  comp f g := ⟨g.fn ∘ f.fn, fun x => (f.monoTag x).trans (g.monoTag _)⟩
def underlying (T : Type v) [PartialOrder T] : TSet.{u} T ⥤ Type u where
  obj X := X.carrier
  map f := ↾f.fn

theorem main : ∀ (T : Type v) [CompleteLattice T] (J : Type u) [SmallCategory J]
    (D : J ⥤ TSet.{u} T),
    (∀ c : Cone (D ⋙ underlying T), IsLimit c →
      ∃ s : Cone D, (underlying T).mapCone s = c ∧ Nonempty (IsLimit s) ∧
        ∀ x : s.pt.carrier, s.pt.tag x = ⨅ j, (D.obj j).tag ((s.π.app j).fn x)) ∧
    (∀ c : Cocone (D ⋙ underlying T), IsColimit c →
      ∃ s : Cocone D, (underlying T).mapCocone s = c ∧ Nonempty (IsColimit s) ∧
        ∀ x : s.pt.carrier, s.pt.tag x = ⨆ j, ⨆ y : (D.obj j).carrier,
          ⨆ (_ : (s.ι.app j).fn y = x), (D.obj j).tag y) := by sorry
end OMA.S_mo_34750
