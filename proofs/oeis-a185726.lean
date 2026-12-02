import OMAStatements.S_oeis_a185726

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a185726.main) := by
  intro h
  obtain ⟨F, D, S, hM, hD, hS⟩ := h
  have hS' : ((1 : PowerSeries ℚ) - PowerSeries.C 4 * PowerSeries.X ^ 1 + PowerSeries.C 6 * PowerSeries.X ^ 2
      - PowerSeries.C 4 * PowerSeries.X ^ 3 + PowerSeries.X ^ 4) * F = (S : PowerSeries ℚ) := by
    have e : ((1 : PowerSeries ℚ) - PowerSeries.C 4 * PowerSeries.X ^ 1 + PowerSeries.C 6 * PowerSeries.X ^ 2
      - PowerSeries.C 4 * PowerSeries.X ^ 3 + PowerSeries.X ^ 4) = (1 - PowerSeries.X) ^ 4 := by
      simp only [map_ofNat, pow_one]; ring
    rw [e]; simpa [OMA.S_oeis_a185726.annihilator] using hS
  have hc : ∀ k < 10, S.coeff k = (if k = 0 then 1 else if k = 1 then -1 else if k = 2 then 2 else 0 : ℚ) := by
    intro k hk
    have := congrArg (PowerSeries.coeff k) hS'
    rw [Polynomial.coeff_coe] at this
    rw [← this]
    have hm := hM
    interval_cases k <;>
      simp only [sub_mul, add_mul, one_mul, mul_assoc, map_add, map_sub, PowerSeries.coeff_C_mul,
        PowerSeries.coeff_X_pow_mul'] <;>
      simp [hm 0 (by norm_num), hm 1 (by norm_num), hm 2 (by norm_num), hm 3 (by norm_num), hm 4 (by norm_num),
        hm 5 (by norm_num), hm 6 (by norm_num), hm 7 (by norm_num), hm 8 (by norm_num), hm 9 (by norm_num),
        OMA.S_oeis_a185726.rowData] <;> norm_num
  have hDS : D * S = OMA.S_oeis_a185726.numerator * OMA.S_oeis_a185726.annihilator := by
    apply Polynomial.coe_injective
    rw [Polynomial.coe_mul, Polynomial.coe_mul, ← hS, mul_left_comm, hD, mul_comm]
  have hP : OMA.S_oeis_a185726.numerator * OMA.S_oeis_a185726.annihilator
      = (1 - Polynomial.X ^ 4) * (1 - Polynomial.X) ^ 4 := rfl
  have hP0 : OMA.S_oeis_a185726.numerator * OMA.S_oeis_a185726.annihilator ≠ 0 := by
    rw [hP]
    intro h0
    have := congrArg (fun p : Polynomial ℚ => p.eval 2) h0
    simp at this
    norm_num at this
  have hdeg : S.natDegree ≤ 8 := by
    have h1 : S ∣ OMA.S_oeis_a185726.numerator * OMA.S_oeis_a185726.annihilator := ⟨D, by rw [← hDS, mul_comm]⟩
    refine (Polynomial.natDegree_le_of_dvd h1 hP0).trans ?_
    rw [hP]; compute_degree
  have hq : S = 1 - Polynomial.X + 2 * Polynomial.X ^ 2 := by
    ext k
    by_cases hk : k < 10
    · rw [hc k hk]
      interval_cases k <;> simp [Polynomial.coeff_one, Polynomial.coeff_X, Polynomial.coeff_X_pow]
    · push Not at hk
      have hq2 : (1 - Polynomial.X + 2 * Polynomial.X ^ 2 : Polynomial ℚ).natDegree ≤ 2 := by compute_degree
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : S.natDegree < k),
        Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : (1 - Polynomial.X + 2 * Polynomial.X ^ 2 : Polynomial ℚ).natDegree < k)]
  have hdvd : (1 - Polynomial.X + 2 * Polynomial.X ^ 2 : Polynomial ℚ) ∣
      -(89 : Polynomial ℚ) - 93 * Polynomial.X := by
    have h1 : (1 - Polynomial.X + 2 * Polynomial.X ^ 2 : Polynomial ℚ) ∣ 128 * ((1 - Polynomial.X ^ 4) * (1 - Polynomial.X) ^ 4) := by
      rw [← hP, ← hDS, ← hq]; exact Dvd.dvd.mul_left (Dvd.intro_left _ rfl) _
    have h2 : (1 - Polynomial.X + 2 * Polynomial.X ^ 2 : Polynomial ℚ) ∣
        (1 - Polynomial.X + 2 * Polynomial.X ^ 2) * (217 - 202 * Polynomial.X + 132 * Polynomial.X ^ 2 + 24 * Polynomial.X ^ 3
          - 240 * Polynomial.X ^ 4 + 224 * Polynomial.X ^ 5 - 64 * Polynomial.X ^ 6) := Dvd.intro _ rfl
    have h3 := (dvd_sub h1 h2)
    convert h3 using 1
    ring
  have hq2 : (1 - Polynomial.X + 2 * Polynomial.X ^ 2 : Polynomial ℚ).natDegree = 2 := by compute_degree!
  have hr : (-(89 : Polynomial ℚ) - 93 * Polynomial.X).natDegree ≤ 1 := by compute_degree
  have h0 := Polynomial.eq_zero_of_dvd_of_natDegree_lt hdvd (by omega)
  have := congrArg (fun p : Polynomial ℚ => p.coeff 0) h0
  simp at this
