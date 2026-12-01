import Mathlib

/-! # Universal functors according to Cohn
https://mathoverflow.net/questions/34657

Use the curried form of the representation. Naturality for a family of mixed
arrows means that pushing forward and pulling back give the same element.
-/
open CategoryTheory Opposite
universe u v u' v' w
namespace OMA.S_mo_34657

theorem main : ∀ {L : Type u} {K : Type u'} [Category.{v} L] [Category.{v'} K]
    (F : Lᵒᵖ ⥤ K ⥤ Type w) (T : L → K)
    (ρ : ∀ A, (F.obj (op A)).obj (T A)),
    (∀ (A : L) (Y : K) (x : (F.obj (op A)).obj Y),
      ∃! g : T A ⟶ Y, (F.obj (op A)).map g (ρ A) = x) →
    ∃ (U : L ⥤ K) (h : ∀ A, U.obj A = T A), ∀ {A B : L} (f : A ⟶ B),
      (F.obj (op A)).map (eqToHom (h A).symm ≫ U.map f ≫ eqToHom (h B)) (ρ A) =
        (F.map f.op).app (T B) (ρ B) := by sorry

end OMA.S_mo_34657
