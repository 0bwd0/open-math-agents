import OMAStatements.S_mo_187535
import Mathlib

open OMA.S_mo_187535

theorem OMA.solution : type_of% @OMA.S_mo_187535.main := by
  intro X R S T
  constructor
  · intro a b h c
    obtain ⟨w, haw, hw⟩ := h
    rcases hw c with hsc | htc
    · exact Or.inl ⟨w, haw, hsc⟩
    · exact Or.inr htc
  · intro a b h c
    obtain ⟨w, hw, hwb⟩ := h
    rcases hw c with hrc | hsc
    · exact Or.inl hrc
    · exact Or.inr ⟨w, hsc, hwb⟩
