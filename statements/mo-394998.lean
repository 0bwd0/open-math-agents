import Mathlib
/-! # Yoneda Lemma from the perspective of Categories = Partial Semigroups
https://mathoverflow.net/questions/394998 -/
namespace OMA.S_mo_394998
open CategoryTheory Opposite
universe u v
variable {C : Type u} [Category.{v} C] {A B : C}
/-- The principal sieve: the elements expressible as a compatible product ending in x. -/
def principal (x : A ⟶ B) : Cᵒᵖ ⥤ Type v where
  obj T := {h : T.unop ⟶ B // ∃ k : T.unop ⟶ A, k ≫ x = h}
  map f := ↾fun h => ⟨f.unop ≫ h.val, by obtain ⟨k,hk⟩ := h.property; exact ⟨f.unop ≫ k, by simp [Category.assoc,hk]⟩⟩
  map_id _ := by ext; simp
  map_comp _ _ := by ext; simp

def compatible (x : A ⟶ B) (U : Cᵒᵖ ⥤ Type v) (a : U.obj (op A)) : Prop :=
  ∀ (T : C) (k l : T ⟶ A), k ≫ x = l ≫ x → U.map k.op a = U.map l.op a

def atGenerator (x : A ⟶ B) (U : Cᵒᵖ ⥤ Type v) (t : principal x ⟶ U) : U.obj (op A) :=
  t.app (op A) ⟨x, 𝟙 A, Category.id_comp x⟩

theorem main : ∀ (C : Type u) [Category.{v} C] (A B : C) (x : A ⟶ B) (U : Cᵒᵖ ⥤ Type v),
  (∃ e : (principal x ⟶ U) ≃ {a // compatible x U a}, ∀ t, (e t).val = atGenerator x U t) ∧
  (∀ b : U.obj (op B), ∃ t, atGenerator x U t = U.map x.op b) ∧
  (IsIso x → Function.Bijective (atGenerator x U)) ∧ Function.Bijective (atGenerator (𝟙 A) U) := by sorry
end OMA.S_mo_394998
