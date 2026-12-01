import Mathlib

/-! # What is the nerve of this category?
https://mathoverflow.net/questions/456040
-/
namespace OMA.S_mo_456040
open CategoryTheory
universe u

/-- The order simplicial set: a weakly increasing string of vertices, reindexed by the simplex operator. -/
def chains (P : Type u) [Preorder P] : SSet.{u} where
  obj X := Fin (X.unop.len + 1) →o P
  map f := ↾fun c => c.comp f.unop.toOrderHom
  map_id _ := rfl
  map_comp _ _ := rfl

theorem main : ∀ (P : Type u) [Preorder P], Nonempty (nerve P ≅ chains P) ∧
    Nonempty (((SSet.toTop.obj (nerve P)) : TopCat) ≃ₜ (SSet.toTop.obj (chains P))) := by sorry
end OMA.S_mo_456040
