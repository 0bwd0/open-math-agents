import OMAStatements.S_mo_380524

theorem OMA.solution : type_of% @OMA.S_mo_380524.main := by
  intro G _ a b ha hb hab h4
  have : orderOf (a * b) = 2 ^ (1 + 1) := by
    apply orderOf_eq_prime_pow
    · intro h2
      apply hab
      have ha' : a⁻¹ = a := by rw [inv_eq_iff_mul_eq_one, ← sq, ha]
      have hb' : b⁻¹ = b := by rw [inv_eq_iff_mul_eq_one, ← sq, hb]
      have h2' : (a * b) * (a * b) = 1 := by rw [← sq]; simpa using h2
      have : a * b = (a * b)⁻¹ := (eq_inv_of_mul_eq_one_left h2')
      rw [this, mul_inv_rev, ha', hb']
    · simpa using h4
  simpa using this
