import OMAStatements.S_oeis_a376925

open OMA.S_oeis_a376925

theorem prime_le_three {q : ℕ} (hq : q.Prime) (h : q ≤ 3) : q = 2 ∨ q = 3 := by
  have := hq.two_le
  interval_cases q
  · left; rfl
  · right; rfl

theorem smooth_cop6 {m : ℕ} (hm : IsSmooth 3 m) (h2 : ¬ 2 ∣ m) (h3 : ¬ 3 ∣ m) : m = 1 := by
  by_contra hne
  have hp := Nat.minFac_prime hne
  have hd := Nat.minFac_dvd m
  rcases prime_le_three hp (hm.2 _ hp hd) with h | h
  · rw [h] at hd
    exact h2 hd
  · rw [h] at hd
    exact h3 hd

theorem smooth_pow2 {m : ℕ} (hm : IsSmooth 3 m) (h3 : ¬ 3 ∣ m) : ∃ a, m = 2 ^ a := by
  refine ⟨m.primeFactorsList.length, Nat.eq_prime_pow_of_unique_prime_dvd hm.1.ne' ?_⟩
  intro d hd hdm
  rcases prime_le_three hd (hm.2 d hd hdm) with h | h
  · exact h
  · rw [h] at hdm
    exact absurd hdm h3

theorem smooth_pow3 {m : ℕ} (hm : IsSmooth 3 m) (h2 : ¬ 2 ∣ m) : ∃ b, m = 3 ^ b := by
  refine ⟨m.primeFactorsList.length, Nat.eq_prime_pow_of_unique_prime_dvd hm.1.ne' ?_⟩
  intro d hd hdm
  rcases prime_le_three hd (hm.2 d hd hdm) with h | h
  · rw [h] at hdm
    exact absurd hdm h2
  · exact h

theorem eq1 (a b : ℕ) (h : 2 ^ a + 1 = 3 ^ b) : 3 ^ b ≤ 9 := by
  by_contra hlt
  push Not at hlt
  have ha : 4 ≤ a := by
    by_contra ha
    push Not at ha
    have : 2 ^ a ≤ 2 ^ 3 := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have h16 : 16 ∣ 2 ^ a := by
    have := Nat.pow_dvd_pow 2 ha
    simpa using this
  have hB16 : 3 ^ b % 16 = 1 := by
    generalize 2 ^ a = A at h h16
    generalize 3 ^ b = B at h
    omega
  have key : 3 ^ b % 16 = 3 ^ (b % 4) % 16 := by
    conv_lhs => rw [← Nat.div_add_mod b 4, pow_add, pow_mul]
    rw [Nat.mul_mod, Nat.pow_mod]
    norm_num
  have hr : b % 4 < 4 := Nat.mod_lt _ (by norm_num)
  have hb0 : b % 4 = 0 := by
    interval_cases hb : b % 4
    · rfl
    · rw [key] at hB16; norm_num at hB16
    · rw [key] at hB16; norm_num at hB16
    · rw [key] at hB16; norm_num at hB16
  have h5 : 3 ^ b % 5 = 1 := by
    rw [← Nat.div_add_mod b 4, hb0, add_zero, pow_mul, Nat.pow_mod]
    norm_num
  have hA5 : 5 ∣ 2 ^ a := by
    generalize 2 ^ a = A at h
    generalize 3 ^ b = B at h h5
    omega
  have := (Nat.Prime.dvd_of_dvd_pow (by norm_num) hA5)
  omega

theorem eq2 (a b : ℕ) (h : 3 ^ b + 1 = 2 ^ a) : 2 ^ a ≤ 4 := by
  by_contra hlt
  push Not at hlt
  have ha : 3 ≤ a := by
    by_contra ha
    push Not at ha
    have : 2 ^ a ≤ 2 ^ 2 := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have h8 : 8 ∣ 2 ^ a := by
    have := Nat.pow_dvd_pow 2 ha
    simpa using this
  have hB8 : 3 ^ b % 8 = 7 := by
    generalize 2 ^ a = A at h h8
    generalize 3 ^ b = B at h
    omega
  have key : 3 ^ b % 8 = 3 ^ (b % 2) % 8 := by
    conv_lhs => rw [← Nat.div_add_mod b 2, pow_add, pow_mul]
    rw [Nat.mul_mod, Nat.pow_mod]
    norm_num
  have hr : b % 2 < 2 := Nat.mod_lt _ (by norm_num)
  interval_cases hb : b % 2
  · rw [key] at hB8; norm_num at hB8
  · rw [key] at hB8; norm_num at hB8

theorem one_add (y : ℕ) (hy : IsSmooth 3 y) (hy1 : IsSmooth 3 (y + 1)) : y + 1 ≤ 9 := by
  have hypos := hy.1
  by_cases h2 : 2 ∣ y
  · have h3 : ¬ 3 ∣ y := by
      intro h3
      have : y + 1 = 1 := smooth_cop6 hy1 (by omega) (by omega)
      omega
    obtain ⟨a, ha⟩ := smooth_pow2 hy h3
    obtain ⟨b, hb⟩ := smooth_pow3 hy1 (by omega)
    have := eq1 a b (by rw [← ha, ← hb])
    omega
  · have h3 : ¬ 3 ∣ y + 1 := by
      intro h3
      have : y = 1 := smooth_cop6 hy h2 (by omega)
      omega
    obtain ⟨b, hb⟩ := smooth_pow3 hy h2
    obtain ⟨a, ha⟩ := smooth_pow2 hy1 h3
    have := eq2 a b (by rw [← ha, ← hb])
    omega

theorem OMA.solution : type_of% @OMA.S_oeis_a376925.main := by
  have hp : Nat.nth Nat.Prime (2 - 1) = 3 := Nat.nth_prime_one_eq_three
  constructor
  · refine ⟨1, 8, by norm_num, ?_, ?_, ?_, rfl⟩
    · rw [hp]
      refine ⟨by norm_num, fun q hq hd => ?_⟩
      have := Nat.le_of_dvd (by norm_num) hd
      have := hq.two_le
      omega
    · rw [hp]
      refine ⟨by norm_num, fun q hq hd => ?_⟩
      have h2 : q ∣ 2 ^ 3 := by norm_num; exact hd
      have := (Nat.Prime.dvd_of_dvd_pow hq h2)
      have := Nat.le_of_dvd (by norm_num) this
      omega
    · rw [hp]
      refine ⟨by norm_num, fun q hq hd => ?_⟩
      have h2 : q ∣ 3 ^ 2 := by norm_num; exact hd
      have := (Nat.Prime.dvd_of_dvd_pow hq h2)
      have := Nat.le_of_dvd (by norm_num) this
      omega
  · rintro s ⟨x, y, hxy, hx, hy, hs, rfl⟩
    rw [hp] at hx hy hs
    have hx0 := hx.1
    have hy0 := hy.1
    have hone : x = 1 ∨ y = 1 := by
      by_contra hne
      push Not at hne
      have hx' : 2 ∣ x ∨ 3 ∣ x := by
        by_contra h
        push Not at h
        exact hne.1 (smooth_cop6 hx h.1 h.2)
      have hy' : 2 ∣ y ∨ 3 ∣ y := by
        by_contra h
        push Not at h
        exact hne.2 (smooth_cop6 hy h.1 h.2)
      have hs' : 2 ∣ x + y ∨ 3 ∣ x + y := by
        by_contra h
        push Not at h
        have := smooth_cop6 hs h.1 h.2
        omega
      have hg : Nat.gcd x y = 1 := hxy
      have k2 : ¬ (2 ∣ x ∧ 2 ∣ y) := by
        rintro ⟨h1, h2⟩
        have := Nat.dvd_gcd h1 h2
        rw [hg] at this
        omega
      have k3 : ¬ (3 ∣ x ∧ 3 ∣ y) := by
        rintro ⟨h1, h2⟩
        have := Nat.dvd_gcd h1 h2
        rw [hg] at this
        omega
      omega
    rcases hone with rfl | rfl
    · rw [add_comm] at hs ⊢
      exact one_add y hy hs
    · exact one_add x hx hs
