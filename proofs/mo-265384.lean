import OMAStatements.S_mo_265384
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_265384.main := by
  intro k
  exact riemannZeta_neg_nat_eq_bernoulli' k
