import OMAStatements.S_mo_343671
import Mathlib

namespace OMA.P343671

open ArithmeticFunction

theorem sig2pow (a : ℕ) :
    sigma 1 (2 ^ (a + 2)) + 2 * sigma 1 (2 ^ a) = 3 * sigma 1 (2 ^ (a + 1)) := by
  rw [sigma_one_apply_prime_pow Nat.prime_two, sigma_one_apply_prime_pow Nat.prime_two,
    sigma_one_apply_prime_pow Nat.prime_two]
  rw [Finset.sum_range_succ _ (a + 2), Finset.sum_range_succ _ (a + 1)]
  ring

theorem core (n : ℕ) (hn : n ≠ 0) :
    (sigma 1 (2 * n) : ℤ) + 2 * (if 2 ∣ n then (sigma 1 (n / 2) : ℤ) else 0)
      = 3 * (sigma 1 n : ℤ) := by
  obtain ⟨k, m, hm, rfl⟩ := Nat.exists_eq_two_pow_mul_odd hn
  have hc : ∀ j, Nat.Coprime (2 ^ j) m := fun j => Nat.Coprime.pow_left j (Nat.coprime_two_left.mpr hm)
  have hmul : ∀ j, sigma 1 (2 ^ j * m) = sigma 1 (2 ^ j) * sigma 1 m := fun j =>
    isMultiplicative_sigma.map_mul_of_coprime (hc j)
  cases k with
  | zero =>
    have h2 : ¬ 2 ∣ 2 ^ 0 * m := by simpa using hm.not_two_dvd_nat
    rw [if_neg h2]
    have : 2 * (2 ^ 0 * m) = 2 ^ 1 * m := by ring
    rw [this, hmul, hmul]
    have : sigma 1 (2 ^ 1) = 3 := by
      rw [sigma_one_apply_prime_pow Nat.prime_two]; decide
    rw [this, pow_zero, isMultiplicative_sigma.map_one]; push_cast; ring
  | succ a =>
    have h2 : 2 ∣ 2 ^ (a + 1) * m := Dvd.dvd.mul_right (dvd_pow_self 2 (Nat.succ_ne_zero a)) m
    rw [if_pos h2]
    have e1 : 2 * (2 ^ (a + 1) * m) = 2 ^ (a + 2) * m := by ring
    have e2 : 2 ^ (a + 1) * m / 2 = 2 ^ a * m := by
      rw [show 2 ^ (a + 1) * m = 2 * (2 ^ a * m) by ring]; simp
    rw [e1, e2, hmul, hmul, hmul]
    have := sig2pow a
    have h' : ((sigma 1 (2 ^ (a + 2)) : ℤ) + 2 * sigma 1 (2 ^ a)) = 3 * sigma 1 (2 ^ (a + 1)) := by
      exact_mod_cast this
    push_cast
    linear_combination (sigma 1 m : ℤ) * h'

noncomputable def S' (N : ℕ) : ℤ := ∑ n ∈ Finset.Icc 1 N, (sigma 1 n : ℤ)

noncomputable def E (M : ℕ) : ℤ := ∑ n ∈ Finset.Icc 1 M, (sigma 1 (2 * n) : ℤ)

noncomputable def A' (N : ℕ) : ℤ := ∑ n ∈ Finset.Icc 1 N, (-1) ^ n * (sigma 1 n : ℤ)

theorem S'_succ (N : ℕ) : S' (N + 1) = S' N + sigma 1 (N + 1) := by
  unfold S'; rw [Finset.sum_Icc_succ_top (by omega)]

theorem E_eq (M : ℕ) : E M = 3 * S' M - 2 * S' (M / 2) := by
  induction M with
  | zero => simp [E, S']
  | succ M ih =>
    have hE : E (M + 1) = E M + sigma 1 (2 * (M + 1)) := by
      unfold E; rw [Finset.sum_Icc_succ_top (by omega)]
    have hc := core (M + 1) (Nat.succ_ne_zero M)
    rw [hE, ih, S'_succ]
    by_cases h : 2 ∣ M + 1
    · rw [if_pos h] at hc
      have : (M + 1) / 2 = M / 2 + 1 := by omega
      rw [this, S'_succ, ← this]
      linear_combination hc
    · rw [if_neg h] at hc
      have : (M + 1) / 2 = M / 2 := by omega
      rw [this]
      linear_combination hc

theorem A'_eq (N : ℕ) : A' N = - S' N + 2 * E (N / 2) := by
  induction N with
  | zero => simp [A', S', E]
  | succ N ih =>
    have hA : A' (N + 1) = A' N + (-1) ^ (N + 1) * sigma 1 (N + 1) := by
      unfold A'; rw [Finset.sum_Icc_succ_top (by omega)]
    rw [hA, ih, S'_succ]
    rcases Nat.even_or_odd (N + 1) with h | h
    · have h1 : (N + 1) / 2 = N / 2 + 1 := by obtain ⟨r, hr⟩ := h; omega
      have h2 : N + 1 = 2 * (N / 2 + 1) := by obtain ⟨r, hr⟩ := h; omega
      have hE : E (N / 2 + 1) = E (N / 2) + sigma 1 (2 * (N / 2 + 1)) := by
        unfold E; rw [Finset.sum_Icc_succ_top (by omega)]
      rw [h1, hE, h.neg_one_pow, ← h2]
      ring
    · have h1 : (N + 1) / 2 = N / 2 := by obtain ⟨r, hr⟩ := h; omega
      rw [h1, h.neg_one_pow]
      ring

end OMA.P343671

theorem OMA.solution : type_of% @OMA.S_mo_343671.main := by
  intro x
  have hA : OMA.S_mo_343671.A (4 * x) = OMA.P343671.A' ⌊4 * x⌋₊ := rfl
  have hS : ∀ y, OMA.S_mo_343671.S y = OMA.P343671.S' ⌊y⌋₊ := fun y => rfl
  have h2 : ⌊2 * x⌋₊ = ⌊4 * x⌋₊ / 2 := by
    rw [← Nat.floor_div_natCast]; congr 1; push_cast; ring
  have h1 : ⌊x⌋₊ = ⌊4 * x⌋₊ / 2 / 2 := by
    rw [← Nat.floor_div_natCast, ← Nat.floor_div_natCast]; congr 1; push_cast; ring
  rw [hA, hS, hS, hS, h2, h1, OMA.P343671.A'_eq, OMA.P343671.E_eq]
  ring
