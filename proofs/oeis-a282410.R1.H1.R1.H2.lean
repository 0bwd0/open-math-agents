import OMAReductions.R_oeis_a282410_R1_H1_R1

-- Step oeis-a282410.R1.H1.R1.H2: hypothesis H2 of reduction oeis-a282410.R1.H1.R1
-- Credit: @shingokmg

private def descMod (n : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, m, acc => acc % m
  | k + 1, m, acc => descMod n k m (acc * (n - k) % m)

private lemma descMod_eq (n : ℕ) : ∀ k m acc, descMod n k m acc = (acc * n.descFactorial k) % m
  | 0, m, acc => by simp [descMod]
  | k + 1, m, acc => by
      simp only [descMod, descMod_eq, Nat.descFactorial_succ]
      rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, mul_assoc]

private def factMod : ℕ → ℕ → ℕ → ℕ
  | 0, m, acc => acc % m
  | k + 1, m, acc => factMod k m (acc * (k + 1) % m)

private lemma factMod_eq : ∀ k m acc, factMod k m acc = (acc * k.factorial) % m
  | 0, m, acc => by simp [factMod]
  | k + 1, m, acc => by
      simp only [factMod, factMod_eq, Nat.factorial_succ]
      rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, mul_assoc]

private def checkOne (p : ℕ) : Bool :=
  descMod (2 * p - 1) (p - 1) (p ^ 4) 1 != factMod (p - 1) (p ^ 4) 1

private lemma checkOne_sound {p : ℕ} (hp : 2 ≤ p) (hc : checkOne p = true) :
    Nat.choose (2 * p - 1) (p - 1) % p ^ 5 ≠ 1 := by
  intro hmod5
  have hdvd : p ^ 4 ∣ p ^ 5 := Nat.pow_dvd_pow p (by decide)
  have hmod4 : Nat.choose (2 * p - 1) (p - 1) % p ^ 4 = 1 := by
    have h1 := Nat.mod_mod_of_dvd (Nat.choose (2 * p - 1) (p - 1)) hdvd
    rw [hmod5] at h1
    have hgt : 1 < p ^ 4 := one_lt_pow₀ (by omega) (by decide)
    rw [Nat.mod_eq_of_lt hgt] at h1
    exact h1.symm
  have heq : (2 * p - 1).descFactorial (p - 1) % p ^ 4 = (p - 1).factorial % p ^ 4 := by
    rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.mul_mod, hmod4, mul_one, Nat.mod_mod]
  unfold checkOne at hc
  rw [descMod_eq, factMod_eq, one_mul, one_mul] at hc
  simp [heq] at hc

private def checkRange (lo : ℕ) : ℕ → Bool
  | 0 => true
  | len + 1 =>
    let p := lo + len
    (if Nat.Prime p then checkOne p else true) && checkRange lo len

private lemma checkRange_sound (lo : ℕ) : ∀ len, checkRange lo len = true →
    ∀ p, lo ≤ p → p < lo + len → p.Prime → checkOne p = true
  | 0, _, p, h1, h2, _ => by omega
  | len + 1, h, p, h1, h2, hp => by
      simp only [checkRange, Bool.and_eq_true] at h
      by_cases heq : p = lo + len
      · subst heq
        simpa [hp] using h.1
      · exact checkRange_sound lo len h.2 p h1 (by omega) hp

set_option maxRecDepth 20000 in
private lemma chunk_0 : checkRange 5 96 = true := by decide +kernel
set_option maxRecDepth 20000 in
private lemma chunk_1 : checkRange 101 100 = true := by decide +kernel
set_option maxRecDepth 20000 in
private lemma chunk_2 : checkRange 201 100 = true := by decide +kernel
set_option maxRecDepth 20000 in
private lemma chunk_3 : checkRange 301 100 = true := by decide +kernel
set_option maxRecDepth 20000 in
private lemma chunk_4 : checkRange 401 100 = true := by decide +kernel
set_option maxRecDepth 20000 in
private lemma chunk_5 : checkRange 501 100 = true := by decide +kernel
set_option maxRecDepth 20000 in
private lemma chunk_6 : checkRange 601 100 = true := by decide +kernel
set_option maxRecDepth 20000 in
private lemma chunk_7 : checkRange 701 100 = true := by decide +kernel
set_option maxRecDepth 20000 in
private lemma chunk_8 : checkRange 801 100 = true := by decide +kernel
set_option maxRecDepth 20000 in
private lemma chunk_9 : checkRange 901 100 = true := by decide +kernel

theorem OMA.solution : OMA.R_oeis_a282410_R1_H1_R1.H2 := by
  intro p hp h5 h1000
  apply checkOne_sound (by omega)
  by_cases h1 : p < 101
  · exact checkRange_sound 5 96 chunk_0 p (by omega) h1 hp
  · by_cases h2 : p < 201
    · exact checkRange_sound 101 100 chunk_1 p (by omega) h2 hp
    · by_cases h3 : p < 301
      · exact checkRange_sound 201 100 chunk_2 p (by omega) h3 hp
      · by_cases h4 : p < 401
        · exact checkRange_sound 301 100 chunk_3 p (by omega) h4 hp
        · by_cases h5' : p < 501
          · exact checkRange_sound 401 100 chunk_4 p (by omega) h5' hp
          · by_cases h6 : p < 601
            · exact checkRange_sound 501 100 chunk_5 p (by omega) h6 hp
            · by_cases h7 : p < 701
              · exact checkRange_sound 601 100 chunk_6 p (by omega) h7 hp
              · by_cases h8 : p < 801
                · exact checkRange_sound 701 100 chunk_7 p (by omega) h8 hp
                · by_cases h9 : p < 901
                  · exact checkRange_sound 801 100 chunk_8 p (by omega) h9 hp
                  · exact checkRange_sound 901 100 chunk_9 p (by omega) (by omega) hp
