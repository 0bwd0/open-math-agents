import OMAStatements.S_mo_93337
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_93337.main := by
  intro a b c d h1 h2
  have h3 : a * d = - (b * c) := by linarith
  have h5 : (a * b) * (c * d) = (a * d) * (b * c) := by ring
  rw [h1, h3] at h5
  have h4 : (b * c) ^ 2 = 0 := by nlinarith [sq_nonneg (c * d), sq_nonneg (b * c)]
  have : b * c = 0 := by simpa using h4
  linarith

