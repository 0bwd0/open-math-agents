import OMAStatements.S_mo_462876

theorem OMA.solution : type_of% @OMA.S_mo_462876.main := by
  constructor
  · intro i j; fin_cases i <;> fin_cases j <;> simp [OMA.S_mo_462876.A]
  · rw [Matrix.charpoly_fin_two]
    simp [OMA.S_mo_462876.A]
    ring_nf
    rw [map_ofNat Polynomial.C 2]
