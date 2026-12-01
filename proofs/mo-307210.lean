import OMAStatements.S_mo_307210
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_307210.main := by
  constructor
  · intro n
    constructor
    · intro hn
      have hprime (p : ℕ) (hp : p.Prime) (hd : p ∣ n) : p = 2 ∨ p = 3 := by
        have h := Nat.totient_dvd_of_dvd hd
        rw [hn, Nat.totient_prime hp] at h
        have hle := Nat.le_of_dvd (by decide : 0 < 2) h
        have := hp.two_le
        omega
      by_cases h3 : 3 ∣ n
      · have h := Nat.eq_or_eq_of_totient_eq_totient h3 (by rw [hn]; decide)
        omega
      · obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd (show n ≠ 1 by
          rintro rfl
          norm_num at hn)
        have h2 : 2 ∣ n := by
          rcases hprime p hp hd with rfl | rfl
          · exact hd
          · exact False.elim (h3 hd)
        obtain ⟨m, hm⟩ := h2
        have hm1 : m ≠ 1 := by
          rintro rfl
          rw [hm] at hn
          norm_num at hn
        obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd hm1
        have hd' : p ∣ n := by rw [hm]; exact dvd_mul_of_dvd_right hd _
        rcases hprime p hp hd' with rfl | rfl
        · obtain ⟨q, rfl⟩ := hd
          have h4 : 4 ∣ n := ⟨q, by simpa [← mul_assoc] using hm⟩
          exact Or.inr (Or.inl (Even.eq_of_totient_eq_totient h4 (by decide)
            (by rw [hn]; decide)).symm)
        · exact False.elim (h3 hd')
    · rintro (rfl | rfl | rfl) <;> decide
  · intro p q hp hq
    constructor
    · intro h
      have hp₀ : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne'
      have hq₀ : (q : ℚ) ≠ 0 := by exact_mod_cast hq.ne'
      field_simp at h
      have hi : (2 : ℤ) * p + 2 * q = (p : ℤ) * q := by
        exact_mod_cast (show (2 : ℚ) * p + 2 * q = (p : ℚ) * q by linarith)
      have hp' : 2 < p := by
        by_contra! he
        have hh := mul_nonneg (show 0 ≤ (q : ℤ) by positivity)
          (show 0 ≤ 2 - (p : ℤ) by exact sub_nonneg.mpr (by exact_mod_cast he))
        have hh' : (0 : ℤ) < p := by exact_mod_cast hp
        nlinarith
      have hq' : 2 < q := by
        by_contra! he
        have hh := mul_nonneg (show 0 ≤ (p : ℤ) by positivity)
          (show 0 ≤ 2 - (q : ℤ) by exact sub_nonneg.mpr (by exact_mod_cast he))
        have hh' : (0 : ℤ) < q := by exact_mod_cast hq
        nlinarith
      have hd : (p - 2) * (q - 2) = 4 := by
        exact_mod_cast
          (show (((p - 2 : ℕ) : ℤ) * ((q - 2 : ℕ) : ℤ)) = 4 by
            rw [Int.natCast_sub hp'.le, Int.natCast_sub hq'.le]
            push_cast
            nlinarith)
      have hb : p - 2 ≤ 4 := Nat.le_of_dvd (by decide) ⟨q - 2, hd.symm⟩
      have hpb : p ≤ 6 := by omega
      interval_cases p <;> omega
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> norm_num
