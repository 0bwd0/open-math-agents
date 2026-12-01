import OMAStatements.S_mo_356329
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_356329.main := by
  intro a b c d hab hbc hcd
  constructor
  · nlinarith [mul_nonneg (sub_nonneg.mpr (le_trans hab hbc)) (sub_nonneg.mpr (le_trans hbc hcd))]
  · nlinarith [mul_nonneg (sub_nonneg.mpr hab) (sub_nonneg.mpr hcd)]