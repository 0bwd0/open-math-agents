import OMAStatements.S_mo_343671

open ArithmeticFunction

namespace OMA.X_mo_343671

noncomputable def s (n : ℕ) : ℤ := (ArithmeticFunction.sigma 1 n : ℤ)

theorem s_two_pow (k : ℕ) : s (2 ^ k) = 2 ^ (k + 1) - 1 := by
  simp only [s, sigma_one_apply_prime_pow Nat.prime_two]
  push_cast
  induction k with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, ih]; ring

theorem s_mul (a o : ℕ) (ho : Odd o) : s (2 ^ a * o) = s (2 ^ a) * s o := by
  have hc : Nat.Coprime (2 ^ a) o :=
    (Nat.prime_two.coprime_iff_not_dvd.mpr (fun h => (Nat.not_even_iff_odd.mpr ho)
      (even_iff_two_dvd.mpr h))).pow_left a
  simp only [s]
  rw [isMultiplicative_sigma.map_mul_of_coprime hc]
  push_cast; ring

theorem key (m : ℕ) (hm : m ≠ 0) :
    s (2 * m) + (if 2 ∣ m then 2 * s (m / 2) else 0) = 3 * s m := by
  obtain ⟨a, o, ho, rfl⟩ := Nat.exists_eq_two_pow_mul_odd hm
  have h2m : 2 * (2 ^ a * o) = 2 ^ (a + 1) * o := by ring
  rw [h2m, s_mul _ _ ho, s_mul _ _ ho, s_two_pow, s_two_pow]
  cases a with
  | zero =>
    have : ¬ 2 ∣ 2 ^ 0 * o := by
      simpa using fun h => (Nat.not_even_iff_odd.mpr ho) (even_iff_two_dvd.mpr h)
    rw [if_neg this]; ring
  | succ b =>
    have hd : 2 ∣ 2 ^ (b + 1) * o := Dvd.dvd.mul_right (dvd_pow_self 2 (Nat.succ_ne_zero b)) o
    rw [if_pos hd]
    have : 2 ^ (b + 1) * o / 2 = 2 ^ b * o := by
      rw [pow_succ]; rw [show 2 ^ b * 2 * o = 2 * (2 ^ b * o) by ring]; simp
    rw [this, s_mul _ _ ho, s_two_pow]
    ring

theorem L2 (N : ℕ) : ∑ n ∈ Finset.Icc 1 N, (-1 : ℤ) ^ n * s n =
    -∑ n ∈ Finset.Icc 1 N, s n + 2 * ∑ m ∈ Finset.Icc 1 (N / 2), s (2 * m) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_Icc_succ_top (by omega), Finset.sum_Icc_succ_top (by omega), ih]
    rcases Nat.even_or_odd (N + 1) with he | ho
    · have h1 : (N + 1) / 2 = N / 2 + 1 := by obtain ⟨r, hr⟩ := he; omega
      have h2 : 2 * (N / 2 + 1) = N + 1 := by obtain ⟨r, hr⟩ := he; omega
      rw [h1, Finset.sum_Icc_succ_top (by omega), h2, he.neg_one_pow]
      ring
    · have h1 : (N + 1) / 2 = N / 2 := by obtain ⟨r, hr⟩ := ho; omega
      rw [h1, ho.neg_one_pow]
      ring

theorem L3 (M : ℕ) : ∑ m ∈ Finset.Icc 1 M, s (2 * m) =
    3 * ∑ m ∈ Finset.Icc 1 M, s m - 2 * ∑ m ∈ Finset.Icc 1 (M / 2), s m := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_Icc_succ_top (by omega), Finset.sum_Icc_succ_top (by omega), ih]
    have hk := key (M + 1) (by omega)
    by_cases hd : 2 ∣ M + 1
    · rw [if_pos hd] at hk
      have h1 : (M + 1) / 2 = M / 2 + 1 := by omega
      rw [h1, Finset.sum_Icc_succ_top (by omega), ← h1]
      linarith
    · rw [if_neg hd] at hk
      have h1 : (M + 1) / 2 = M / 2 := by omega
      rw [h1]
      linarith

end OMA.X_mo_343671

open OMA.X_mo_343671 in
theorem OMA.solution : type_of% @OMA.S_mo_343671.main := by
  intro x
  have hf2 : ⌊2 * x⌋₊ = ⌊4 * x⌋₊ / 2 := by
    rw [← Nat.floor_div_natCast]; congr 1; push_cast; ring
  have hf1 : ⌊x⌋₊ = ⌊4 * x⌋₊ / 2 / 2 := by
    rw [Nat.div_div_eq_div_mul, ← Nat.floor_div_natCast]; congr 1; push_cast; ring
  simp only [OMA.S_mo_343671.A, OMA.S_mo_343671.S]
  rw [hf2, hf1]
  have e := L2 ⌊4 * x⌋₊
  have e2 := L3 (⌊4 * x⌋₊ / 2)
  simp only [s] at e e2
  rw [e, e2]
  ring
