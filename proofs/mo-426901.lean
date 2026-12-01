import OMAStatements.S_mo_426901
import Mathlib
open CategoryTheory CategoryTheory.Limits

theorem OMA.solution : type_of% @OMA.S_mo_426901.main := by
  intro C _ _ _ _ A B X i j _ _ _ h
  have hz : IsZero (pullback i j) := IsZero.of_iso (isZero_zero C) (h.uniqueUpToIso (isZero_zero C).isInitial)
  constructor
  intro T f g he
  let d := f - g
  have hd : d ≫ biprod.desc i j = 0 := by simp [d, Preadditive.sub_comp, he]
  have de : d ≫ biprod.fst ≫ i + d ≫ biprod.snd ≫ j = 0 := by
    rw [← Preadditive.comp_add, ← biprod.desc_eq]; exact hd
  have eq : (d ≫ biprod.fst) ≫ i = (-(d ≫ biprod.snd)) ≫ j := by
    rw [Preadditive.neg_comp, Category.assoc, Category.assoc]; exact eq_neg_of_add_eq_zero_left de
  let l := pullback.lift _ _ eq
  have hl : l = 0 := hz.eq_of_tgt _ _
  have e₁ : d ≫ biprod.fst = 0 := by
    rw [← pullback.lift_fst _ _ eq, ← show l = pullback.lift _ _ eq from rfl, hl, zero_comp]
  have e₂ : -(d ≫ biprod.snd) = 0 := by
    rw [← pullback.lift_snd _ _ eq, ← show l = pullback.lift _ _ eq from rfl, hl, zero_comp]
  apply sub_eq_zero.mp
  change d = 0
  apply biprod.hom_ext <;> simp_all
