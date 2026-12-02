import OMAStatements.S_mo_287773

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_287773.main := by
  have r0 : OMA.S_mo_287773.rts 0 = √2 := rfl
  have r1 : OMA.S_mo_287773.rts 1 = √2 := rfl
  have r2 : OMA.S_mo_287773.rts 2 = -√2 := rfl
  have r3 : OMA.S_mo_287773.rts 3 = -√2 := rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Fin.prod_univ_four, r0, r1, r2, r3]
    simp only [Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_ofNat,
      map_neg]
    have h2 : (C √2 : ℝ[X]) ^ 2 = 2 := by
      rw [← C_pow, Real.sq_sqrt (by norm_num)]
      rfl
    linear_combination (-(2 * X ^ 2 - (C √2 : ℝ[X]) ^ 2 - 2)) * h2
  · intro i
    fin_cases i <;> simp [OMA.S_mo_287773.rts, irrational_sqrt_two, irrational_sqrt_two.neg]
  · apply Finset.prod_eq_zero (Finset.mem_univ (0 : Fin 4))
    apply Finset.prod_eq_zero (show (1 : Fin 4) ∈ Finset.Ioi 0 by decide)
    simp [OMA.S_mo_287773.rts]
  · rintro ⟨c, hc, h⟩
    obtain ⟨m, hm⟩ : ∃ m : ℕ, 4 / c < m := exists_nat_gt (4 / c)
    have hm1 : 1 ≤ m := by
      have : (0 : ℝ) < m := lt_trans (by positivity) hm
      exact_mod_cast this
    have hN : 0 < m ^ 3 := by positivity
    obtain ⟨k, hk0, hkN, hk⟩ := Real.exists_nat_abs_mul_sub_round_le √2 hN
    have hsum : ∑ i, |OMA.S_mo_287773.rts i * k - round (OMA.S_mo_287773.rts i * k)| ≤
        4 * |(k : ℝ) * √2 - round ((k : ℝ) * √2)| := by
      rw [Fin.sum_univ_four, r0, r1, r2, r3]
      have hneg : |-√2 * k - round (-√2 * k)| ≤ |(k : ℝ) * √2 - round ((k : ℝ) * √2)| := by
        have := round_le (-√2 * k) (-round ((k : ℝ) * √2))
        calc |-√2 * k - round (-√2 * k)| ≤ |-√2 * k - ((-round ((k : ℝ) * √2) : ℤ) : ℝ)| := this
          _ = |(k : ℝ) * √2 - round ((k : ℝ) * √2)| := by
            rw [← abs_neg]
            congr 1
            push_cast
            ring
      have hpos : |√2 * k - round (√2 * k)| = |(k : ℝ) * √2 - round ((k : ℝ) * √2)| := by
        rw [mul_comm]
      linarith
    have hlow := h k hk0
    have hkr : ((m ^ 3 : ℕ) : ℝ) ^ (-(1 / 3 : ℝ)) ≤ (k : ℝ) ^ (-(1 / 3 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos (by exact_mod_cast hk0) (by exact_mod_cast hkN) (by norm_num)
    have hm3 : ((m ^ 3 : ℕ) : ℝ) ^ (-(1 / 3 : ℝ)) = (m : ℝ)⁻¹ := by
      push_cast
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      norm_num
      exact Real.rpow_neg_one (m : ℝ)
    rw [hm3] at hkr
    have hk' : |(k : ℝ) * √2 - round ((k : ℝ) * √2)| ≤ 1 / ((m : ℝ) ^ 3 + 1) := by
      have := hk
      push_cast at this
      exact this
    have hmpos : (0 : ℝ) < m := by exact_mod_cast hm1
    have key : c * (m : ℝ)⁻¹ ≤ 4 / ((m : ℝ) ^ 3 + 1) := by
      calc c * (m : ℝ)⁻¹ ≤ c * (k : ℝ) ^ (-(1 / 3 : ℝ)) := by
            exact mul_le_mul_of_nonneg_left hkr hc.le
        _ ≤ _ := hlow
        _ ≤ 4 * |(k : ℝ) * √2 - round ((k : ℝ) * √2)| := hsum
        _ ≤ 4 * (1 / ((m : ℝ) ^ 3 + 1)) := by linarith
        _ = 4 / ((m : ℝ) ^ 3 + 1) := by ring
    have hm4 : 4 < c * m := by
      rw [div_lt_iff₀ hc] at hm
      linarith
    have hmm : (m : ℝ) ≤ (m : ℝ) ^ 2 := by
      have : (1 : ℝ) ≤ m := by exact_mod_cast hm1
      nlinarith
    rw [inv_eq_one_div, mul_one_div, div_le_div_iff₀ hmpos (by positivity)] at key
    nlinarith
