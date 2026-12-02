import OMAStatements.S_mo_231675

theorem OMA.solution : type_of% @OMA.S_mo_231675.main := by
  intro d t hd
  constructor
  · intro x
    have hd' : (0 : ℝ) < d := by exact_mod_cast hd
    rw [div_le_iff₀ hd', mul_comm (t : ℝ)]
    constructor <;> intro h <;> exact_mod_cast h
  · simp
