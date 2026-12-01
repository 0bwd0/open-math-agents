import OMAStatements.S_mo_379473
import Mathlib
open CategoryTheory OMA.S_mo_379473
namespace IsomDiagonalProof
universe u v
variable {G : Type u} [Groupoid.{v} G] {a b : G}
private def value (P : Cone a b) := P.left ≪≫ P.right.symm
private theorem compat (P Q : Cone a b) : Nonempty (Arrow P Q) ↔ value P = value Q := by
  constructor
  · rintro ⟨⟨h, hl, hr⟩⟩
    apply Iso.ext
    change P.left.hom ≫ P.right.inv = Q.left.hom ≫ Q.right.inv
    rw [← cancel_mono Q.right.hom]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rw [← hr, Iso.inv_hom_id_assoc, hl]
  · intro h
    have hh := congrArg Iso.hom h
    change P.left.hom ≫ P.right.inv = Q.left.hom ≫ Q.right.inv at hh
    refine ⟨⟨P.right.inv ≫ Q.right.hom, ?_, by simp⟩⟩
    rw [← Category.assoc, hh]
    simp
private def E (a b : G) : Classes a b ≃ (a ≅ b) where
  toFun := Quot.lift value (fun P Q h => (compat P Q).mp h)
  invFun s := Quot.mk _ (⟨b, s, Iso.refl b⟩ : Cone a b)
  left_inv := by
    intro q
    induction q using Quot.inductionOn with
    | _ P => apply Quot.sound; apply (compat _ _).mpr; apply Iso.ext; simp [value]
  right_inv := by intro s; apply Iso.ext; simp [value]
end IsomDiagonalProof
open IsomDiagonalProof
theorem OMA.solution : type_of% @OMA.S_mo_379473.main := by
  refine ⟨fun _ _ a b => E a b, fun _ _ _ _ _ => rfl, ?_, ?_⟩
  · intro G _ a b P Q
    refine ⟨⟨fun h k => Subtype.ext ((cancel_epi P.left.hom).mp (h.property.1.trans k.property.1.symm))⟩, compat P Q⟩
  · intro G H _ _ F a b c d i j P
    apply Iso.ext
    change (i.hom ≫ F.map P.left.hom) ≫ F.map P.right.inv ≫ j.inv = i.hom ≫ F.map (P.left.hom ≫ P.right.inv) ≫ j.inv
    simp [Category.assoc]
