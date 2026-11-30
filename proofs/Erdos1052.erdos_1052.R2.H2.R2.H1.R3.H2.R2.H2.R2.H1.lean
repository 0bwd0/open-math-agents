import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R3_H2_R2_H2_R2
import Mathlib.Data.Nat.Factorization.Basic

-- For an odd prime, 1 + p^e is twice an odd number when e is even or p is 1 mod 4.

private theorem factorization_two_of_mod_four {n : ℕ} (h : n % 4 = 2) :
    n.factorization 2 = 1 := by
  have hd : n = 2 * (2 * (n / 4) + 1) := by
    have := Nat.div_add_mod n 4
    omega
  have hodd : Odd (2 * (n / 4) + 1) := by
    rw [Nat.odd_iff]
    omega
  have hcop : Nat.Coprime 2 (2 * (n / 4) + 1) := by
    rw [Nat.prime_two.coprime_iff_not_dvd, ← even_iff_two_dvd]
    exact Nat.not_even_iff_odd.mpr hodd
  rw [hd, Nat.factorization_mul_apply_of_coprime hcop, Nat.prime_two.factorization_self]
  have hzero : (2 * (n / 4) + 1).factorization 2 = 0 := by
    rw [Nat.factorization_eq_zero_iff]
    exact Or.inr (Or.inl (by
      rw [← even_iff_two_dvd]
      exact Nat.not_even_iff_odd.mpr hodd))
  omega

private theorem odd_sq_mod_four {p : ℕ} (hp : Odd p) : p ^ 2 % 4 = 1 := by
  obtain ⟨k, rfl⟩ := hp
  have : (2 * k + 1) ^ 2 = 4 * (k * (k + 1)) + 1 := by ring
  rw [this, Nat.add_mod, Nat.mul_mod_right]

private theorem even_pow_mod_four {p k : ℕ} (hp : Odd p) : p ^ (k + k) % 4 = 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hk : k.succ + k.succ = k + k + 2 := by omega
    rw [hk, pow_add, Nat.mul_mod, ih, show p ^ 2 % 4 = 1 from odd_sq_mod_four hp]

private theorem one_mod_four_pow {p e : ℕ} (h : p % 4 = 1) : p ^ e % 4 = 1 := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [pow_succ, Nat.mul_mod, h, ih]

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R3_H2_R2_H2_R2.H1 := by
  intro p e hp hne hcase
  have hodd : Odd p := hp.odd_of_ne_two hne
  have hpow : p ^ e % 4 = 1 := by
    rcases hcase with he | hmod
    · obtain ⟨k, rfl⟩ := he
      exact even_pow_mod_four hodd
    · exact one_mod_four_pow hmod
  apply factorization_two_of_mod_four
  omega

