import Mathlib

/-! # When is the unit of left Kan extension pointwise monic?
https://mathoverflow.net/questions/510734
-/
namespace OMA.S_mo_510734
open CategoryTheory
universe u

/-- A compatible binary colouring over the comma category above `F.obj c`.
At `(a,t)` the labels to be coloured are subsets of `Hom(a,c)`. -/
def HasColour {C D : Type u} [SmallCategory C] [SmallCategory D]
    (F : C ⥤ D) (c : C) : Prop :=
  ∃ B : ∀ a : C, (F.obj a ⟶ F.obj c) → Set (a ⟶ c) → Prop,
    (∀ (a b : C) (g : a ⟶ b) (t : F.obj b ⟶ F.obj c) (P : Set (a ⟶ c)),
      B a (F.map g ≫ t) P ↔ B b t {k | g ≫ k ∈ P}) ∧
    ∀ P, B c (𝟙 _) P ↔ 𝟙 c ∈ P

theorem main : ∀ {C D : Type u} [SmallCategory C] [SmallCategory D] (F : C ⥤ D),
    (∀ (X : C ⥤ Type u) (c : C), Mono ((F.leftKanExtensionUnit X).app c)) ↔
      ∀ c, HasColour F c := by sorry
end OMA.S_mo_510734
