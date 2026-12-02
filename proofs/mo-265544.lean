import OMAStatements.S_mo_265544


theorem OMA.solution : type_of% @OMA.S_mo_265544.main := by
  intro p hp
  haveI := Fact.mk hp
  exact ZMod.exists_sq_eq_neg_one_iff
