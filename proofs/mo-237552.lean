import OMAStatements.S_mo_237552

open OMA.S_mo_237552 Real HurwitzKernelBounds

theorem OMA.solution : type_of% @OMA.S_mo_237552.main := by
  intro t ht
  have e (x : ℝ) (k : ℤ) : -π * k ^ 2 * x = -π * x * k ^ 2 := by ring
  refine ⟨?_, ?_⟩
  · simp only [Theta, e, tsum_exp_neg_mul_int_sq (one_div_pos.2 ht), div_div_eq_mul_div, div_one,
      sqrt_eq_rpow, div_rpow zero_le_one ht.le, one_rpow, one_mul]
  · rw [Theta, tsum_int_eq_zero_add_two_mul_tsum_pnat (fun k => by simp)
      ((summable_f_int 0 0 ht).congr fun k => by simp [f_int])]
    simp only [Int.cast_natCast, tsum_pnat_eq_tsum_succ (f := fun n : ℕ => rexp (-π * (n : ℝ) ^ 2 * t))]
    simp [nsmul_eq_mul]
