import OMAStatements.S_mo_337098
import Mathlib
open CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_337098.main := by
  intro C _ D _ W L _ _ hsat X Y
  constructor
  · rintro ⟨i⟩
    obtain ⟨φ, hφ⟩ := Localization.exists_leftFraction L W i.hom
    have hs : IsIso (L.map φ.s) := Localization.inverts L W _ φ.hs
    have he : i.hom ≫ L.map φ.s = L.map φ.f := by
      rw [hφ]
      simp [MorphismProperty.LeftFraction.map]
    have hf : IsIso (L.map φ.f) := he ▸ (inferInstance : IsIso (i.hom ≫ L.map φ.s))
    exact .trans _ _ _ (.rel _ _ ⟨φ.f, hsat _ hf⟩) (.symm _ _ (.rel _ _ ⟨φ.s, φ.hs⟩))
  · intro h
    induction h with
    | rel A B h =>
      obtain ⟨f, hf⟩ := h
      haveI := Localization.inverts L W f hf
      exact ⟨asIso (L.map f)⟩
    | refl A => exact ⟨Iso.refl _⟩
    | symm A B _ ih => exact ih.elim fun i => ⟨i.symm⟩
    | trans A B E _ _ ih ij => exact ih.elim fun i => ij.elim fun j => ⟨i ≪≫ j⟩
