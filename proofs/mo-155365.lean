import OMAStatements.S_mo_155365
import Mathlib

open OMA.S_mo_155365 CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_155365.main := by
  intro C _ F
  refine ⟨⟨?_, ?_⟩, fun X Y => ⟨?_, ?_⟩⟩
  · rintro ⟨b₁, f₁⟩ ⟨b₂, f₂⟩ h
    simp only [Subtype.mk.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, h2⟩ := h
    cases h2
    rfl
  · rintro ⟨⟨c, ⟨D, d⟩⟩, h⟩
    dsimp only at h
    subst h
    exact ⟨⟨c, d⟩, rfl⟩
  · rintro ⟨b₁, f₁⟩ ⟨b₂, f₂⟩ h
    simp only [Subtype.mk.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, h2⟩ := h
    cases h2
    rfl
  · rintro ⟨⟨b, ⟨mb, mf⟩⟩, h⟩
    dsimp only at h
    subst h
    exact ⟨⟨b, mf⟩, rfl⟩
