import Mathlib

/-! # Trying to decode a module functor
https://mathoverflow.net/questions/459416 -/

namespace OMA.S_mo_459416
open CategoryTheory
universe u v

variable {A : Type u} [CommRing A] {R : Type v} [CommMonoid R]

def ders (α : R →* A) (U : ModuleCat.{u} A) : Submodule A (A → U) where
  carrier := {D | (∀ r, D (α r) = 0) ∧ ∀ a b, D (a*b) = a • D b + b • D a}
  zero_mem' := by simp
  add_mem' := by
    rintro D E ⟨hD,lD⟩ ⟨hE,lE⟩
    constructor
    · intro r; simp [hD, hE]
    · intro a b; simp [lD, lE, smul_add, add_add_add_comm]
  smul_mem' := by
    rintro c D ⟨hD,lD⟩
    constructor
    · intro r; simp [hD]
    · intro a b; simp [lD, smul_add, smul_smul, mul_comm]

theorem main : ∀ (α : R →* A), ∃ F : ModuleCat.{u} A ⥤ ModuleCat.{u} A,
    ∃ e : ∀ U, F.obj U ≃ₗ[A] ders α U,
    ∀ (U V : ModuleCat.{u} A) (f : U ⟶ V) (D : F.obj U) (a : A),
      (e V (F.map f D)).val a = f ((e U D).val a) := by sorry
end OMA.S_mo_459416
