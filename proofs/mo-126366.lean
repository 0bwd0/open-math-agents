import OMAStatements.S_mo_126366

theorem OMA.solution : type_of% @OMA.S_mo_126366.main := by
  intro p a hp ha
  haveI := Fact.mk hp
  rw [← ZMod.natCast_eq_natCast_iff]
  push_cast
  apply ZMod.pow_card_sub_one_eq_one
  rw [Ne, ZMod.natCast_eq_zero_iff]
  exact ha
