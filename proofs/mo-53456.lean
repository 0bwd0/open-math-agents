import OMAStatements.S_mo_53456

theorem OMA.solution : type_of% @OMA.S_mo_53456.main := by
  intro p n hp
  letI : Fact p.Prime := ⟨hp⟩
  exact sub_one_mul_padicValNat_factorial n
