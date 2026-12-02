import OMAStatements.S_mo_270860

theorem OMA.solution : type_of% @OMA.S_mo_270860.main := by
  intro a b ha lam hlam
  dsimp only
  constructor
  · intro h
    have hz := congrFun h (0 : Fin 2)
    change Complex.I * (a : ℂ) = 0 at hz
    exact (mul_ne_zero Complex.I_ne_zero (by exact_mod_cast ha)) hz
  · funext i
    fin_cases i
    · simp [OMA.S_mo_270860.M, Matrix.mulVec, dotProduct, Fin.sum_univ_two, smul_eq_mul,
        mul_comm]
    · simp [OMA.S_mo_270860.M, Matrix.mulVec, dotProduct, Fin.sum_univ_two, smul_eq_mul]
      rw [← pow_two, hlam]
      linear_combination ((a : ℂ) * (b : ℂ)) * Complex.I_mul_I
