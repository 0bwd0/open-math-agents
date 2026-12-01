import OMAStatements.S_oeis_a216328

open UniqueFactorizationMonoid OMA.S_oeis_a216328

theorem OMA.solution : type_of% @OMA.S_oeis_a216328.main := by
  let b (k : ℕ) : ℕ := 243 ^ (84 * k + 1)
  have hmem (k : ℕ) : b k ∈ abcValues := by
    have hmod : 243 ^ 84 ≡ 1 [MOD 245] := by decide
    have hm : b k ≡ 243 [MOD 245] := by
      dsimp [b]
      rw [pow_succ, pow_mul]
      simpa using (hmod.pow k).mul_right 243
    have hd : 245 ∣ b k + 2 :=
      Nat.modEq_zero_iff_dvd.mp ((hm.add_right 2).trans (by decide))
    obtain ⟨t, ht⟩ := hd
    have hpos : 0 < t := by omega
    have hr (k : ℕ) : radical (b k) = 3 := by
      dsimp [b]
      rw [radical_pow _ (by omega)]
      change radical ((3 : ℕ) ^ 5) = 3
      simpa using radical_pow_of_prime (Nat.prime_iff.mp (by decide : Nat.Prime 3))
        (by decide : 5 ≠ 0)
    have hr2 : radical (2 : ℕ) = 2 := by
      simpa using radical_of_prime (Nat.prime_iff.mp Nat.prime_two)
    have hr245 : radical (245 : ℕ) = 35 := by
      rw [show (245 : ℕ) = 5 * 7 ^ 2 by decide, radical_mul (Nat.coprime_iff_isRelPrime.mp (by decide))]
      have h5 : radical (5 : ℕ) = 5 := by
        simpa using radical_of_prime (Nat.prime_iff.mp (by decide : Nat.Prime 5))
      have h7 : radical ((7 : ℕ) ^ 2) = 7 := by
        simpa using radical_pow_of_prime (Nat.prime_iff.mp (by decide : Nat.Prime 7))
          (by decide : 2 ≠ 0)
      rw [h5, h7]
      decide
    have hrad : radical (b k + 2) ≤ 35 * t := by
      rw [ht]
      have he : radical (245 * t) ∣ radical (245 : ℕ) * radical t := radical_mul_dvd
      rw [hr245] at he
      have ht' : radical t ≤ t := Nat.radical_le_self_iff.mpr hpos.ne'
      exact (Nat.le_of_dvd (by positivity) he).trans (Nat.mul_le_mul_left _ ht')
    have hrb : radical (2 * b k) ≤ 6 := by
      have he : radical (2 * b k) ∣ radical (2 : ℕ) * radical (b k) := radical_mul_dvd
      rw [hr2, hr] at he
      exact Nat.le_of_dvd (by decide) he
    have hfin : radical (2 * b k * (b k + 2)) ≤ 6 * (35 * t) := by
      have he : radical (2 * b k * (b k + 2)) ∣
        radical (2 * b k) * radical (b k + 2) := radical_mul_dvd
      exact (Nat.le_of_dvd (by positivity) he).trans (Nat.mul_le_mul hrb hrad)
    refine ⟨by dsimp [b]; positivity, ?_, by omega⟩
    rw [Nat.coprime_two_left]
    exact (show Odd (243 : ℕ) by decide).pow
  refine ⟨hmem, ?_⟩
  have hb : StrictMono b := by
    intro i j hij
    exact pow_lt_pow_right₀ (by decide) (by omega)
  exact (Set.infinite_range_of_injective hb.injective).mono (by rintro _ ⟨k, rfl⟩; exact hmem k)
