import OMAStatements.S_mo_172798
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_172798.main := by
  intro a b c d k x y
  simp [Matrix.det_fin_two_of]
  ring
