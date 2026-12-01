import OMAStatements.S_mo_459416
import Mathlib

open CategoryTheory OMA.S_mo_459416
universe u v
private def post {A : Type u} [CommRing A] {R : Type v} [CommMonoid R]
    (α : R →* A) {U V : ModuleCat.{u} A} (f : U ⟶ V) : ders α U →ₗ[A] ders α V where
  toFun D := ⟨fun a => f (D.val a), by
    obtain ⟨h,l⟩ := D.property
    constructor
    · intro r; simp [h]
    · intro a b; simp [l, map_add, map_smul]⟩
  map_add' D E := by ext a; simp
  map_smul' c D := by ext a; simp

theorem OMA.solution : type_of% @OMA.S_mo_459416.main := by
  intro A _ R _ α
  let F : ModuleCat A ⥤ ModuleCat A := {
    obj := fun U => ModuleCat.of A (ders α U)
    map := fun f => ModuleCat.ofHom (post α f)
    map_id := by intro U; ext D; rfl
    map_comp := by intro U V W f g; ext D; rfl }
  exact ⟨F, fun U => LinearEquiv.refl A (ders α U), fun _ _ _ _ _ => rfl⟩
