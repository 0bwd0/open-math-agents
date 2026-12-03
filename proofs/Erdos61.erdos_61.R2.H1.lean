import OMAReductions.R_Erdos61_erdos_61_R2

theorem OMA.solution : OMA.R_Erdos61_erdos_61_R2.H1 := by
  intro hcore m H
  obtain ⟨k, hk, h⟩ := hcore m H
  refine ⟨(k : ℝ)⁻¹, by positivity, ?_⟩
  unfold Erdos61.IsErdosHajnalLowerBound
  filter_upwards [h] with n hn G hG
  have hpow : ∀ a : ℕ, n ≤ a ^ k → (n : ℝ) ^ (k : ℝ)⁻¹ ≤ (a : ℝ) := by
    intro a ha
    have haR : (n : ℝ) ≤ (a : ℝ) ^ k := by exact_mod_cast ha
    calc (n : ℝ) ^ (k : ℝ)⁻¹
        ≤ ((a : ℝ) ^ k) ^ (k : ℝ)⁻¹ :=
          Real.rpow_le_rpow (Nat.cast_nonneg n) haR (by positivity)
      _ = (a : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg a),
              mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (by omega)), Real.rpow_one]
  rcases hn G hG with h1 | h2
  · exact Or.inl (hpow _ h1)
  · exact Or.inr (hpow _ h2)
