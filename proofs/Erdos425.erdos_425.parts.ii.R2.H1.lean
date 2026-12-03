import OMAReductions.R_Erdos425_erdos_425_parts_ii_R2

theorem OMA.solution : OMA.R_Erdos425_erdos_425_parts_ii_R2.H1 := by
  intro h r hr
  obtain ⟨C, hC⟩ := h r hr
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have h2r_pos : 0 < 2 * r := by omega
  have h2r_real_pos : (0 : ℝ) < (2 * r : ℝ) := by positivity
  set C' : ℝ := (C : ℝ) ^ ((1 : ℝ) / (2 * (r : ℝ))) + 1
  have hC'_pos : 0 < C' := by positivity
  refine ⟨C', hC'_pos, ?_⟩
  filter_upwards [hC, Filter.eventually_ge_atTop 1] with n hn hn1 A hAsub hAprod
  by_cases hle : A.card ≤ Nat.primeCounting n
  · have hle_r : (A.card : ℝ) ≤ (Nat.primeCounting n : ℝ) := by exact_mod_cast hle
    have hnn : (0 : ℝ) ≤ C' * (n : ℝ) ^ (((r : ℝ) + 1) / (2 * (r : ℝ))) := by positivity
    linarith
  · push_neg at hle
    have hbound : (A.card - Nat.primeCounting n) ^ (2 * r) ≤ C * n ^ (r + 1) :=
      hn A hAsub hAprod
    have hbound_r : ((A.card : ℝ) - (Nat.primeCounting n : ℝ)) ^ (2 * r) ≤
        (C : ℝ) * (n : ℝ) ^ (r + 1) := by
      have hcast : (((A.card - Nat.primeCounting n : ℕ) : ℝ)) =
          (A.card : ℝ) - (Nat.primeCounting n : ℝ) := Nat.cast_sub (le_of_lt hle)
      rw [← hcast]
      exact_mod_cast hbound
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hC_nn : (0 : ℝ) ≤ (C : ℝ) := Nat.cast_nonneg C
    set R : ℝ := (C : ℝ) ^ ((1 : ℝ) / (2 * (r : ℝ))) * (n : ℝ) ^ (((r : ℝ) + 1) / (2 * (r : ℝ)))
    have hR_nn : 0 ≤ R := by positivity
    have hR_pow : R ^ (2 * r) = (C : ℝ) * (n : ℝ) ^ (r + 1) := by
      dsimp only [R]
      rw [mul_pow, ← Real.rpow_natCast _ (2 * r), ← Real.rpow_natCast _ (2 * r),
        ← Real.rpow_mul hC_nn, ← Real.rpow_mul hn_pos.le]
      have he1 : (1 : ℝ) / (2 * (r : ℝ)) * ((2 * r : ℕ) : ℝ) = 1 := by
        push_cast; field_simp [hr_pos.ne']
      have he2 : ((r : ℝ) + 1) / (2 * (r : ℝ)) * ((2 * r : ℕ) : ℝ) = ((r + 1 : ℕ) : ℝ) := by
        push_cast; field_simp [hr_pos.ne']
      rw [he1, he2, Real.rpow_one, Real.rpow_natCast]
    have hdiff_le_R : (A.card : ℝ) - (Nat.primeCounting n : ℝ) ≤ R := by
      by_contra hgt
      push_neg at hgt
      have hpow_lt : R ^ (2 * r) < ((A.card : ℝ) - (Nat.primeCounting n : ℝ)) ^ (2 * r) :=
        pow_lt_pow_left₀ hgt hR_nn h2r_pos.ne'
      linarith
    have hR_le : R ≤ C' * (n : ℝ) ^ (((r : ℝ) + 1) / (2 * (r : ℝ))) := by
      dsimp only [R, C']
      have hnp : (0 : ℝ) ≤ (n : ℝ) ^ (((r : ℝ) + 1) / (2 * (r : ℝ))) := by positivity
      nlinarith
    linarith
