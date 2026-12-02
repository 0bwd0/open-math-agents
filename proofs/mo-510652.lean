import OMAStatements.S_mo_510652
import Mathlib

theorem OMA.comp_dvd_258 (k : ℕ) (hk : 5 ≤ k) (hp : ¬ k.Prime) : k ∣ (k - 1).factorial := by
  obtain ⟨a, ha, ha2, hak⟩ := Nat.exists_dvd_of_not_prime2 (by omega) hp
  obtain ⟨b, rfl⟩ := ha
  have hb : 2 ≤ b := by
    rcases Nat.lt_or_ge b 2 with h | h
    · interval_cases b; simp_all; simp_all
    · exact h
  have hbk : b < a * b := by nlinarith
  rcases lt_trichotomy a b with h | h | h
  · -- a < b < a*b
    have h1 : b.factorial ∣ (a * b - 1).factorial := Nat.factorial_dvd_factorial (by omega)
    have h2 : a * b ∣ b.factorial := by
      obtain ⟨c, hc⟩ : ∃ c, b = c + 1 := ⟨b - 1, by omega⟩
      rw [hc, Nat.factorial_succ, mul_comm a]
      exact Nat.mul_dvd_mul_left _ (Nat.dvd_factorial (by omega) (by omega))
    exact h2.trans h1
  · subst h
    have ha3 : 3 ≤ a := by
      rcases Nat.lt_or_ge a 3 with h | h
      · interval_cases a; omega
      · exact h
    have h1 : (2 * a).factorial ∣ (a * a - 1).factorial :=
      Nat.factorial_dvd_factorial (by have := Nat.mul_le_mul_right a ha3; omega)
    have h2 : a * (2 * a) ∣ (2 * a).factorial := by
      obtain ⟨c, hc⟩ : ∃ c, 2 * a = c + 1 := ⟨2 * a - 1, by omega⟩
      rw [hc, Nat.factorial_succ, mul_comm a]
      exact Nat.mul_dvd_mul_left _ (Nat.dvd_factorial (by omega) (by omega))
    have h3 : a * a ∣ a * (2 * a) := ⟨2, by ring⟩
    exact h3.trans (h2.trans h1)
  · -- b < a : symmetric
    have h1 : a.factorial ∣ (a * b - 1).factorial := Nat.factorial_dvd_factorial (by have := Nat.mul_le_mul_left a hb; omega)
    have h2 : a * b ∣ a.factorial := by
      obtain ⟨c, hc⟩ : ∃ c, a = c + 1 := ⟨a - 1, by omega⟩
      rw [hc, Nat.factorial_succ]
      exact Nat.mul_dvd_mul_left _ (Nat.dvd_factorial (by omega) (by omega))
    exact h2.trans h1

theorem OMA.den_ne_258 (k : ℕ) (hk : 2 ≤ k) :
    Complex.exp (-2 * Real.pi * Complex.I / k) - 1 ≠ 0 := by
  intro h
  rw [sub_eq_zero, Complex.exp_eq_one_iff] at h
  obtain ⟨n, hn⟩ := h
  have hk0 : (k : ℂ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have h2 : ((n * k : ℤ) : ℂ) = ((-1 : ℤ) : ℂ) := by
    push_cast
    field_simp at hn
    linear_combination -hn
  have h3 : n * (k : ℤ) = -1 := by exact_mod_cast h2
  have h4 : (k : ℤ) ∣ 1 := ⟨-n, by linarith⟩
  have h5 := Int.le_of_dvd one_pos h4
  omega

theorem OMA.term_258 (k : ℕ) (hk : 5 ≤ k) :
    (Complex.exp (2 * Real.pi * Complex.I * ((k - 1).factorial : ℂ) / k) - 1) /
        (Complex.exp (-2 * Real.pi * Complex.I / k) - 1) = if k.Prime then 1 else 0 := by
  have hk0 : (k : ℂ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  split_ifs with hp
  · rw [div_eq_one_iff_eq (OMA.den_ne_258 k (by omega))]
    have hw := (Nat.prime_iff_fac_equiv_neg_one (show k ≠ 1 by omega)).mp hp
    have hd : k ∣ (k - 1).factorial + 1 := by
      rw [← ZMod.natCast_eq_zero_iff]
      push_cast
      rw [hw]; ring
    obtain ⟨q, hq⟩ := hd
    have hq' : ((k - 1).factorial : ℂ) + 1 = k * q := by exact_mod_cast hq
    have : 2 * Real.pi * Complex.I * ((k - 1).factorial : ℂ) / k =
        -2 * Real.pi * Complex.I / k + ((q : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      rw [show ((k - 1).factorial : ℂ) = k * q - 1 by linear_combination hq']
      field_simp
      push_cast
      ring
    rw [this, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  · have hd := OMA.comp_dvd_258 k hk hp
    obtain ⟨q, hq⟩ := hd
    have hq' : ((k - 1).factorial : ℂ) = k * q := by exact_mod_cast hq
    have : 2 * Real.pi * Complex.I * ((k - 1).factorial : ℂ) / k =
        ((q : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      rw [hq']
      field_simp
      push_cast
      ring
    rw [this, Complex.exp_int_mul_two_pi_mul_I, sub_self, zero_div]

theorem OMA.solution : type_of% @OMA.S_mo_510652.main := by
  intro n hn
  induction n with
  | zero => omega
  | succ m ih =>
    rcases Nat.lt_or_ge 5 m with h | h
    · rw [Finset.sum_Icc_succ_top (by omega), OMA.term_258 (m + 1) (by omega), ← add_assoc, ← ih h]
      rw [Nat.primeCounting, Nat.primeCounting]
      unfold Nat.primeCounting'
      rw [Nat.count_succ Nat.Prime (m + 1)]
      push_cast
      split_ifs <;> simp
    · have : m = 5 := by omega
      subst this
      rw [Finset.sum_Icc_succ_top (by omega), Finset.sum_Icc_succ_top (by omega),
        Finset.Icc_eq_empty (by omega), Finset.sum_empty, OMA.term_258 5 (by omega),
        OMA.term_258 6 (by omega)]
      have h5 : Nat.Prime 5 := by norm_num
      have h6 : ¬ Nat.Prime 6 := by norm_num
      have hpc : Nat.primeCounting 6 = 3 := by decide
      rw [if_pos h5, if_neg h6, hpc]
      norm_num
