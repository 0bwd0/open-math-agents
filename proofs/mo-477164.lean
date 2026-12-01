import OMAStatements.S_mo_477164
import Mathlib
open CategoryTheory CategoryTheory.Limits

theorem OMA.solution : type_of% @OMA.S_mo_477164.main := by
  intro A _ _ _ B C i hi
  constructor
  · constructor
    · intro h
      exact ⟨retraction i, by rw [IsSplitMono.id]; infer_instance⟩
    · rintro ⟨t, ht⟩
      let r := t ≫ inv (i ≫ t)
      exact ⟨⟨⟨r, by simp [r, ← Category.assoc]⟩⟩⟩
  · intro t ht hk
    let r := t ≫ inv (i ≫ t)
    have hir : i ≫ r = 𝟙 B := by simp [r, ← Category.assoc]
    let p := 𝟙 C - r ≫ i
    have hpt : p ≫ t = 0 := by simp [p, r, Preadditive.sub_comp, Category.assoc]
    let q := kernel.lift t p hpt
    have hq : q ≫ kernel.ι t = p := kernel.lift_ι _ _ _
    have hiq : i ≫ q = 0 := by
      apply (cancel_mono (kernel.ι t)).1
      rw [Category.assoc, hq]
      simp [p, Preadditive.comp_sub, ← Category.assoc, hir]
    have hkr : kernel.ι t ≫ r = 0 := by simp [r, ← Category.assoc]
    have hkq : kernel.ι t ≫ q = 𝟙 _ := by
      apply (cancel_mono (kernel.ι t)).1
      rw [Category.assoc, hq]
      simp [p, Preadditive.comp_sub, ← Category.assoc, hkr]
    refine ⟨⟨biprod.desc i (kernel.ι t), biprod.lift r q, ?_, ?_⟩, ?_⟩
    · apply biprod.hom_ext'
      · apply biprod.hom_ext <;> simp [Category.assoc, hir, hiq]
      · apply biprod.hom_ext <;> simp [Category.assoc, hkr, hkq]
    · rw [biprod.lift_desc, hq]
      dsimp [p]
      abel
    · apply biprod.hom_ext <;> simp [Category.assoc, hir, hiq]
