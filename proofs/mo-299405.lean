import OMAStatements.S_mo_299405

open OMA.S_mo_299405 in
theorem OMA.solution : type_of% @OMA.S_mo_299405.main := by
  intro n x
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ, density,
      Real.log_div (Real.exp_ne_zero _) (by positivity), Real.log_exp, Nat.cast_succ]
    ring
