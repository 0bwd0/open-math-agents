import OMAStatements.S_mo_126366
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_126366.main := by
  intro p a hp hpa
  exact Nat.ModEq.pow_card_sub_one_eq_one hp (Nat.coprime_comm.1 ((Nat.Prime.coprime_iff_not_dvd hp).2 hpa))
