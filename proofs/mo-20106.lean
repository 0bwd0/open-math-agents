import OMAStatements.S_mo_20106
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_20106.main := by
  intro R _ n
  exact MvPolynomial.esymmAlgHom_fin_bijective R n
