import OMAStatements.S_mo_446265
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_446265.main := by
  intro G _ hall
  obtain ⟨g, h, hg, hh, hgh⟩ := hall 1 2 3 (by decide) (by decide) (by decide)
  have hg' : g = 1 := orderOf_eq_one_iff.mp hg
  rw [hg', one_mul, hh] at hgh
  omega
