import OMAStatements.S_mo_356272
import Mathlib

open OMA.S_mo_356272

theorem OMA.solution : type_of% @OMA.S_mo_356272.main := by
  intro R Q _ _ _
  refine ⟨?_, ?_, ?_⟩
  · intro H X Y _ _ _ _ _ _ _ i hi g
    exact H.out i hi g
  · intro H X _ _ _ i hi g
    exact H X R i hi g
  · intro H r hr q
    obtain ⟨h, hh⟩ := H R (LinearMap.toSpanSingleton R R r) hr (LinearMap.toSpanSingleton R Q q)
    refine ⟨h 1, ?_⟩
    calc
      r • h 1 = h (r • (1 : R)) := (h.map_smul r 1).symm
      _ = h ((LinearMap.toSpanSingleton R R r) 1) := by simp
      _ = (LinearMap.toSpanSingleton R Q q) 1 := hh 1
      _ = q := by simp
