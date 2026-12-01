import Mathlib
/-! # Restricted Yoneda Lemma?
https://mathoverflow.net/questions/498032

Compute the hom-set as the set-theoretic limit of the values of the presheaf over the opposite comma category.
-/
namespace OMA.S_mo_498032
open CategoryTheory Opposite
universe u₁ u₂ v₁ v₂
theorem main : ∀ {B : Type u₁} {C : Type u₂} [Category.{v₁} B] [Category.{v₂} C]
    (ι : B ⥤ C) (c : C) (F : Bᵒᵖ ⥤ Type v₂),
    Nonempty (((ι.op ⋙ yoneda.obj c) ⟶ F) ≃
      { x : (a : CostructuredArrow ι c) → F.obj (op a.left) //
        ∀ {a b : CostructuredArrow ι c} (f : a ⟶ b), F.map f.left.op (x b) = x a }) := by sorry
end OMA.S_mo_498032
