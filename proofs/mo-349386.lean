import OMAStatements.S_mo_349386
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_349386.main := by
  intro e₁ e₂ h
  revert h
  revert e₁ e₂
  decide
