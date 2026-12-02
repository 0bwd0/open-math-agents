import OMAStatements.S_mo_401827
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_401827.main := by
  refine ⟨fun X _ S w => Iff.rfl, fun p => ⟨?_, ?_⟩⟩
  · constructor
    · rintro ⟨-, h⟩ hnp
      have := h false (by
        rintro a (rfl | ha)
        · exact le_rfl
        · exact absurd ha hnp)
      exact absurd this (by decide)
    · intro hp
      refine ⟨fun a _ => Bool.le_true a, fun b hb => ?_⟩
      by_contra hc
      apply hp
      intro hp'
      exact hc (hb true (Or.inr hp'))
  · constructor
    · rintro ⟨-, h⟩
      obtain ⟨a, ha, hab⟩ := h false (by decide)
      rcases ha with rfl | ha
      · exact absurd le_rfl hab
      · exact ha
    · intro hp
      refine ⟨fun a _ => Bool.le_true a, fun b hb => ⟨true, Or.inr hp, hb⟩⟩
