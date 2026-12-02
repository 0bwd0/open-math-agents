import OMAStatements.S_mo_356329
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_356329.main := by
  intro a b c d h1 h2 h3
  constructor
  · nlinarith [mul_nonneg (sub_nonneg.2 (h2.trans h3)) (sub_nonneg.2 (h1.trans h2))]
  · nlinarith [mul_nonneg (sub_nonneg.2 h3) (sub_nonneg.2 h1)]
