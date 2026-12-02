import OMAStatements.S_mo_333764

theorem OMA.solution : type_of% @OMA.S_mo_333764.main := by
  intro n hn
  rcases hn with rfl | rfl
  · refine ⟨Polynomial.C 9 * Polynomial.X ^ 4, Polynomial.C 3 * Polynomial.X - Polynomial.C 9 * Polynomial.X ^ 4, 1 - Polynomial.C 9 * Polynomial.X ^ 3, ?_, ?_⟩
    · rw [Polynomial.natDegree_C_mul_X_pow _ _ (by norm_num)]; norm_num
    · simp only [Nat.cast_one]
      have : (Polynomial.C (9:ℤ)) = 9 := rfl
      have h3 : (Polynomial.C (3:ℤ)) = 3 := rfl
      rw [this, h3]; ring
  · refine ⟨1 + Polynomial.C 6 * Polynomial.X ^ 3, 1 - Polynomial.C 6 * Polynomial.X ^ 3, -(Polynomial.C 6 * Polynomial.X ^ 2), ?_, ?_⟩
    · have : (1 + Polynomial.C (6:ℤ) * Polynomial.X ^ 3).natDegree = 3 := by
        compute_degree!
      omega
    · have : (Polynomial.C (6:ℤ)) = 6 := rfl
      rw [this]; push_cast; ring
