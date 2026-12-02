import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R2_H2_R1_H1_R2

theorem OMA.aux_main : ∀ n p i : ℕ, i ≤ n → p ∣ n - i → p ≤ 2 * ((n - i) / p) → p ^ 2 ≤ 2 * n := by
  intro n p i _ hd h
  obtain ⟨q, hq⟩ := hd
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · simp
  · rw [hq, Nat.mul_div_cancel_left q hp] at h
    have : p * p ≤ p * (2 * q) := Nat.mul_le_mul_left p h
    have h3 : p * q ≤ n := by omega
    nlinarith

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R2_H2_R1_H1_R2.H2 := OMA.aux_main
