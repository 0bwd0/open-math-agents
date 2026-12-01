import OMAStatements.S_mo_506666
import Mathlib

open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open OMA.S_mo_506666

private lemma fixed_point_of_trace {C : Type*} [Category C] [CartesianMonoidalCategory C]
    [SymmetricCategory C] (t : TraceStructure C) {X : C} (g : X ⟶ X) :
    ∃ x : 𝟙_ C ⟶ X, x ≫ g = x := by
  let f : 𝟙_ C ⊗ X ⟶ X ⊗ X := lift (snd (𝟙_ C) X ≫ g) (snd (𝟙_ C) X ≫ g)
  let u : 𝟙_ C ⊗ X ⟶ X ⊗ X := lift (snd (𝟙_ C) X) (snd (𝟙_ C) X)
  refine ⟨t.tr f, ?_⟩
  rw [← t.tightening_right f g]
  have h1 : f ≫ (g ▷ X) = (𝟙_ C ◁ g) ≫ (u ≫ (g ▷ X)) := by
    simp only [f, u, lift_whiskerRight, comp_lift]
    rw [← Category.assoc, whiskerLeft_snd, Category.assoc]
  have h2 : (u ≫ (g ▷ X)) ≫ (X ◁ g) = f := by
    simp only [f, u, lift_whiskerRight, lift_whiskerLeft]
  rw [h1, ← t.sliding (u ≫ (g ▷ X)) g, h2]

theorem OMA.solution : type_of% @OMA.S_mo_506666.main := by
  refine ⟨?_, fun C _ _ _ ⟨t⟩ X g => fixed_point_of_trace t g⟩
  intro h
  obtain ⟨t⟩ := h (Type 0)
  obtain ⟨x, hx⟩ := fixed_point_of_trace t (X := Bool) (TypeCat.ofHom not)
  have hval := congrArg (fun k : 𝟙_ (Type 0) ⟶ Bool => k PUnit.unit) hx
  exact Bool.not_ne_self (x PUnit.unit) hval
