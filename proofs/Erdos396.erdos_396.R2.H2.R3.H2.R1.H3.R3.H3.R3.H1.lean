import OMAReductions.R_Erdos396_erdos_396_R2_H2_R3_H2_R1_H3_R3_H3_R3

theorem OMA.aux_main : ∀ p n r : ℕ, p.Prime → 1 ≤ r → p ≤ 2 * ((n / p ^ r) % p) →
    ∃ j : ℕ, 2 ≤ j ∧ p ^ j ≤ 2 * (n % p ^ j) := by
  intro p n r _ hr h
  refine ⟨r + 1, by omega, ?_⟩
  rw [Nat.mod_pow_succ, pow_succ]
  have : p ^ r * p ≤ p ^ r * (2 * (n / p ^ r % p)) := Nat.mul_le_mul_left _ h
  nlinarith [Nat.zero_le (n % p ^ r)]

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R1_H3_R3_H3_R3.H1 := OMA.aux_main
