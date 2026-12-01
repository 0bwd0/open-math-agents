import OMAStatements.S_mo_447673
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_447673.main := by
  intro a k x hk hax
  constructor
  · intro h
    have hs := (mul_eq_zero.mp h).resolve_left hk
    have he := Real.sq_sqrt (sub_nonneg.mpr hax)
    rw [hs] at he
    linarith
  · rintro rfl
    simp