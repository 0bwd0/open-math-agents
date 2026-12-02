import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R3_H3_R2_H1_R2
import Mathlib

/-!
# Step `H2` of the reduction `Erdos1052.erdos_1052.R2.H2.R2.H1.R3.H3.R2.H1.R2`.

-/

-- Credit: @TnzGit

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R3_H3_R2_H1_R2.H2 := by
  intro p e hp hp2 h3 he
  obtain ⟨m, rfl⟩ := (odd_iff_exists_bit1 (α := ℕ)).1 he
  rw [Nat.pow_add, Nat.pow_mul, Nat.pow_one]
  have hsq : p ^ 2 % 4 = 1 := by
    rw [Nat.pow_mod, h3]
  have hpow : (p ^ 2) ^ m % 4 = 1 := by
    rw [Nat.pow_mod, hsq]
    norm_num
  have hsum : (1 + (p ^ 2) ^ m * p) % 4 = 0 := by
    rw [Nat.add_mod, Nat.mul_mod, hpow, h3]
  have h4 : 4 ∣ 1 + (p ^ 2) ^ m * p := Nat.dvd_of_mod_eq_zero hsum
  have hn : 1 + (p ^ 2) ^ m * p ≠ 0 := by positivity
  have h22 : 2 ^ 2 ∣ 1 + (p ^ 2) ^ m * p := by
    rw [show (2 : ℕ) ^ 2 = 4 by norm_num]
    exact h4
  exact (Nat.prime_two.pow_dvd_iff_le_factorization hn).mp h22
