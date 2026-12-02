import OMAStatements.S_mo_357098
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_357098.main := by
  intro F _ _ χ ψ h1 h2
  exact gaussSum_mul_gaussSum_eq_card h1 h2
