import OMAReductions.R_opg_multicolour_erdos_hajnal_conjecture_R1

open OMA.S_opg_multicolour_erdos_hajnal_conjecture

theorem OMA.solution : OMA.R_opg_multicolour_erdos_hajnal_conjecture_R1.H1 := by
  intro hcore k m χ hk hm
  obtain ⟨t, ht, h⟩ := hcore k m χ hk hm
  refine ⟨(t : ℝ)⁻¹, by positivity, ?_⟩
  intro n col
  rcases h n col with h1 | ⟨S, hcard, hcol⟩
  · exact Or.inl h1
  · refine Or.inr ⟨S, ?_, hcol⟩
    have hcardR : (n : ℝ) ≤ (S.card : ℝ) ^ t := by exact_mod_cast hcard
    calc (n : ℝ) ^ (t : ℝ)⁻¹
        ≤ ((S.card : ℝ) ^ t) ^ (t : ℝ)⁻¹ :=
          Real.rpow_le_rpow (Nat.cast_nonneg n) hcardR (by positivity)
      _ = (S.card : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg S.card),
              mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (by omega)), Real.rpow_one]
