import OMAStatements.S_mo_38982
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_38982.main := by
  intro a b c hab hbc
  ext x
  simp only [Set.mem_diff, Set.mem_Ioo, Set.mem_union, Set.mem_singleton_iff]
  constructor
  · rintro ⟨⟨ha, hc⟩, h⟩
    by_contra hn
    rcases lt_or_gt_of_ne hn with hb | hb
    · exact h (Or.inl ⟨ha, hb⟩)
    · exact h (Or.inr ⟨hb, hc⟩)
  · rintro rfl
    simp [hab, hbc]
