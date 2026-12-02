import OMAStatements.S_mo_307210
import Mathlib
theorem OMA.mo307210_tot (n : ℕ) (h : n.totient = 2) : n ∣ 12 := by
  have hn : n ≠ 0 := by rintro rfl; simp at h
  have key : ∀ d, d ∣ n → d.totient ∣ 2 := fun d hd => h ▸ Nat.totient_dvd_of_dvd hd
  obtain ⟨a, m, hm2, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn 2 (by norm_num)
  have hm0 : m ≠ 0 := by rintro rfl; simp at hm2
  obtain ⟨b, k, hk3, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm0 3 (by norm_num)
  have ha : a ≤ 2 := by
    by_contra hc
    have h8 : 2 ^ 3 ∣ 2 ^ a * (3 ^ b * k) :=
      Dvd.dvd.mul_right (Nat.pow_dvd_pow 2 (by omega)) _
    have := key _ h8
    norm_num [Nat.totient_prime_pow] at this
    revert this; decide
  have hb : b ≤ 1 := by
    by_contra hc
    have h9 : 3 ^ 2 ∣ 2 ^ a * (3 ^ b * k) :=
      Dvd.dvd.mul_left (Dvd.dvd.mul_right (Nat.pow_dvd_pow 3 (by omega)) _) _
    have := key _ h9
    rw [Nat.totient_prime_pow Nat.prime_three (by norm_num)] at this
    revert this; decide
  have hk : k = 1 := by
    rw [Nat.eq_one_iff_not_exists_prime_dvd]
    intro p hp hpk
    have hp2 : p ≠ 2 := by
      rintro rfl
      exact hm2 (Dvd.dvd.mul_left hpk _)
    have hp3 : p ≠ 3 := by rintro rfl; exact hk3 hpk
    have hp5 : 5 ≤ p := by
      have := hp.two_le
      rcases Nat.lt_or_ge p 5 with h5 | h5
      · interval_cases p <;> simp_all <;> exact absurd hp (by decide)
      · exact h5
    have := key p (Dvd.dvd.mul_left (Dvd.dvd.mul_left hpk _) _)
    rw [Nat.totient_prime hp] at this
    have := Nat.le_of_dvd (by norm_num) this
    omega
  subst hk
  interval_cases a <;> interval_cases b <;> norm_num

theorem OMA.solution : type_of% @OMA.S_mo_307210.main := by
  refine ⟨fun n => ⟨fun h => ?_, ?_⟩, fun p q hp hq => ⟨fun h => ?_, ?_⟩⟩
  · have h12 := OMA.mo307210_tot n h
    have hle : n ≤ 12 := Nat.le_of_dvd (by norm_num) h12
    interval_cases n <;> simp_all <;> revert h <;> decide
  · rintro (rfl | rfl | rfl) <;> decide
  · have hp' : (p : ℚ) ≠ 0 := by positivity
    have hq' : (q : ℚ) ≠ 0 := by positivity
    field_simp at h
    have h2 : (q + p) * 2 = p * q := by exact_mod_cast h
    have hp3 : 3 ≤ p := by
      by_contra hc
      have : p * q ≤ 2 * q := Nat.mul_le_mul_right q (by omega)
      omega
    have hq3 : 3 ≤ q := by
      by_contra hc
      have : p * q ≤ p * 2 := Nat.mul_le_mul_left p (by omega)
      omega
    have hp6 : p ≤ 6 := by
      by_contra hc
      have : 7 * q ≤ p * q := Nat.mul_le_mul_right q (by omega)
      nlinarith
    have hq6 : q ≤ 6 := by
      by_contra hc
      have : p * 7 ≤ p * q := Nat.mul_le_mul_left p (by omega)
      nlinarith
    interval_cases p <;> interval_cases q <;> omega
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> norm_num

