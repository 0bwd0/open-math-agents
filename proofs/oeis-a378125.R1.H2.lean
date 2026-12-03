import OMAReductions.R_oeis_a378125_R1

private theorem large_parameter (m : ℤ) (hm : 6 < m ∨ m < -6) :
    ∃ x y : ℚ, y ^ 2 + (((m : ℚ) + 1) * x + 1) * y = x * (x + 1) ^ 2 ∧
      (36 * x + 3 * (((m : ℚ) + 1) ^ 2 + 8)).den ≠ 1 := by
  have hm0 : (m : ℚ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
  let x := ((m : ℚ) ^ 2 + 3 * m + 1) / m ^ 2
  let y := (2 * (m : ℚ) + 1) ^ 2 / m ^ 3
  refine ⟨x, y, ?_, ?_⟩
  · dsimp [x, y]
    field_simp
    ring
  · intro hd
    let z := (36 * x + 3 * (((m : ℚ) + 1) ^ 2 + 8)).num
    have hz : (z : ℚ) = 36 * x + 3 * (((m : ℚ) + 1) ^ 2 + 8) :=
      Rat.coe_int_num_of_den_eq_one hd
    have hq : (m : ℚ)^2 * (z - 3 * ((m+1 : ℚ)^2 + 8)) = 36 * (m^2 + 3*m + 1) := by
      rw [hz]
      dsimp [x]
      field_simp
      ring
    have hi : m^2 * (z - 3*((m+1)^2+8)) = 36*(m^2+3*m+1) := by exact_mod_cast hq
    have dv : m^2 ∣ (36 : ℤ) := by
      refine ⟨(z-3*((m+1)^2+8))*(1-3*m) + 36*(8+3*m), ?_⟩
      linear_combination -(1-3*m)*hi
    have bound := Int.le_of_dvd (show (0:ℤ) < 36 by decide) dv
    rcases hm with h | h
    · nlinarith [mul_nonneg (show 0 ≤ m-7 by omega) (show 0 ≤ m+7 by omega)]
    · nlinarith [mul_nonneg (show 0 ≤ -m-7 by omega) (show 0 ≤ -m+7 by omega)]

theorem OMA.solution : OMA.R_oeis_a378125_R1.H2 := by
  intro m hm
  by_cases h : 6 < m ∨ m < -6
  · exact large_parameter m h
  have hlo : -6 ≤ m := by omega
  have hhi : m ≤ 6 := by omega
  interval_cases m <;> try omega
  · refine ⟨(1410 / 361 : ℚ), (155526 / 6859 : ℚ), ?_⟩
    norm_num
  · refine ⟨(11 / 25 : ℚ), (-81 / 125 : ℚ), ?_⟩
    norm_num
  · refine ⟨(5 / 16 : ℚ), (-49 / 64 : ℚ), ?_⟩
    norm_num
  · refine ⟨(-87 / 784 : ℚ), (-1681 / 21952 : ℚ), ?_⟩
    norm_num
  · refine ⟨(16 / 49 : ℚ), (169 / 343 : ℚ), ?_⟩
    norm_num
  · refine ⟨(-4 / 25 : ℚ), (-49 / 125 : ℚ), ?_⟩
    norm_num
  · refine ⟨(-6 / 121 : ℚ), (-1058 / 1331 : ℚ), ?_⟩
    norm_num
  · refine ⟨(24 / 361 : ℚ), (-9075 / 6859 : ℚ), ?_⟩
    norm_num
  · refine ⟨(29 / 16 : ℚ), (81 / 64 : ℚ), ?_⟩
    norm_num
  · refine ⟨(41 / 25 : ℚ), (121 / 125 : ℚ), ?_⟩
    norm_num
  · refine ⟨(966 / 3025 : ℚ), (-565494 / 166375 : ℚ), ?_⟩
    norm_num
