import OMAReductions.R_OeisA71532_conjecture2_R1

theorem OMA.solution : OMA.R_OeisA71532_conjecture2_R1.H1 := by
  rintro ⟨N, hN⟩
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨hpos, hsq⟩ := hN n hn
  have ha_pos : (0 : ℝ) < (OeisA71532.a n : ℝ) := by exact_mod_cast hpos
  have hsq_r : (n : ℝ) < (OeisA71532.a n : ℝ) ^ 2 := by exact_mod_cast hsq
  have hsqrt : Real.sqrt (n : ℝ) < Real.sqrt ((OeisA71532.a n : ℝ) ^ 2) :=
    Real.sqrt_lt_sqrt (Nat.cast_nonneg n) hsq_r
  rwa [Real.sqrt_sq ha_pos.le] at hsqrt
