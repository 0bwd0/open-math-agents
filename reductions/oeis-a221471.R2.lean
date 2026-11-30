import OMAStatements.S_oeis_a221471

/-!
# Square differences of Lucas numbers

This reduction classifies every same-parity pair of distinct indices and all gaps one
and three. The two remaining hypotheses concern opposite-parity pairs at gap at least
five, one hypothesis for each parity of the upper index. For an even upper index it also
uses the previously verified sector that bounds the lower index.

The same-parity classification is Theorem 8 of Şiar and Keskin (2021). The proof below
uses the standard Lucas shift congruence, Jacobi reciprocity for a Lucas quotient, and
the Fibonacci multiplication-by-five identity. A short descent for the equation
u² - 5v² = -1 supplies the quartic obstruction.

Credit: @vick33, @jh005479-sudo (PR #154934), and @perturbedmuffin (factorization).
The upper-index estimates, finite initial check, enumeration, recurrence, and power-series
bridge are adapted from @jh005479-sudo's reduction, with its supporting identities reused
from the proofs below.

Sources: https://oeis.org/A221471
https://doi.org/10.18514/MMN.2021.2852
https://doi.org/10.1007/s12044-014-0194-3
https://www.mathstat.dal.ca/FQ/Scanned/2-2/cohn2.pdf
-/

namespace OMA.A221471
open S_oeis_a221471
open scoped goldenRatio

theorem lucas_pos (n : ℕ) : 0 < L n := by
  induction n using Nat.twoStepInduction with
  | zero => decide
  | one => decide
  | more n h0 h1 => rw [L]; omega

theorem lucas_binet (n : ℕ) : (L n : ℝ) = φ ^ n + ψ ^ n := by
  induction n using Nat.twoStepInduction with
  | zero => norm_num [L]
  | one => simp [L, Real.goldenRatio_add_goldenConj]
  | more n h0 h1 =>
    rw [L, Int.cast_add, h1, h0]
    simp only [pow_add, pow_one, Real.goldenRatio_sq, Real.goldenConj_sq]
    ring

theorem lucas_trace (m t : ℕ) : L (m + 2 * t) + (-1 : ℤ) ^ t * L m = L t * L (m + t) := by
  have hprod : φ ^ t * ψ ^ t = (-1 : ℝ) ^ t := by
    rw [← mul_pow, Real.goldenRatio_mul_goldenConj]
  apply Int.cast_injective (α := ℝ)
  push_cast
  rw [lucas_binet, lucas_binet, lucas_binet, lucas_binet, ← hprod]
  rw [show 2 * t = t + t by omega]
  simp only [pow_add]
  ring

theorem lucas_double (t : ℕ) : L (2 * t) = L t ^ 2 - 2 * (-1 : ℤ) ^ t := by
  have h := lucas_trace 0 t
  norm_num [L] at h
  nlinarith

private theorem trace_shift (Q : ℕ → ℤ) (t : ℕ)
    (trace : ∀ n : ℕ, Q (n + 2 * t) + (-1 : ℤ) ^ t * Q n = L t * Q (n + t))
    (m u : ℕ) :
    Q (m + 2 * t * u) ≡ (-((-1 : ℤ) ^ t)) ^ u * Q m [ZMOD L t] := by
  induction u with
  | zero => simp
  | succ u ih =>
    have hstep (n : ℕ) : Q (n + 2 * t) ≡ -((-1 : ℤ) ^ t) * Q n [ZMOD L t] := by
      apply Int.modEq_iff_dvd.mpr
      refine ⟨-Q (n + t), ?_⟩
      linear_combination -(trace n)
    rw [show m + 2 * t * (u + 1) = (m + 2 * t * u) + 2 * t by ring, pow_succ']
    refine (hstep (m + 2 * t * u)).trans ?_
    simpa only [mul_assoc] using Int.ModEq.mul (Int.ModEq.refl (n := L t) (-((-1 : ℤ) ^ t))) ih

theorem lucas_shift (m t u : ℕ) :
    L (m + 2 * t * u) ≡ (-((-1 : ℤ) ^ t)) ^ u * L m [ZMOD L t] :=
  trace_shift L t (fun n => lucas_trace n t) m u

private theorem lucas_double_modfour {t : ℕ} (ht : Even t) (hmod : L t % 4 = 3) :
    L (2 * t) % 4 = 3 := by
  have h : L t ≡ 3 [ZMOD 4] := by simpa [Int.ModEq] using hmod
  have he := (h.pow 2).sub (Int.ModEq.refl (n := 4) 2)
  have hd : L (2 * t) = L t ^ 2 - 2 := by rw [lucas_double, ht.neg_one_pow, mul_one]
  rw [← hd] at he
  simpa [Int.ModEq] using he

/-- Factor a positive multiple of four with odd quotient and index modulus 3 mod 4. -/
theorem lucas_shift_decomposition (s : ℕ) (hs : 0 < s) :
    ∃ t u : ℕ, 2 ≤ t ∧ Even t ∧ L t % 4 = 3 ∧ Odd u ∧ 4 * s = 2 * t * u := by
  induction s using Nat.strong_induction_on with
  | h s ih =>
    by_cases hodd : Odd s
    · exact ⟨2, s, by decide, by decide, by decide, hodd, by ring⟩
    have hs2 : s = 2 * (s / 2) := by
      rw [Nat.odd_iff] at hodd
      omega
    obtain ⟨t, u, ht, he, hm, hu, htu⟩ := ih (s / 2) (by omega) (by omega)
    refine ⟨2 * t, u, by omega, ⟨t, by ring⟩, lucas_double_modfour he hm, hu, ?_⟩
    calc
      4 * s = 2 * (4 * (s / 2)) := by omega
      _ = 2 * (2 * t * u) := by rw [htu]
      _ = 2 * (2 * t) * u := by ring

/-- The negative of a unit square cannot be a square modulo a number congruent to 3 mod 4. -/
theorem neg_sq_not_sq {M : ℕ} (hM : M % 4 = 3) {a x : ℤ} (hc : a.gcd (M : ℤ) = 1) :
    ¬ x ^ 2 ≡ -(a ^ 2) [ZMOD (M : ℤ)] := by
  intro h
  have ho : Odd M := Nat.odd_iff.mpr (Nat.odd_of_mod_four_eq_three hM)
  have he : jacobiSym (x ^ 2) M = jacobiSym (-(a ^ 2)) M := jacobiSym.mod_left' h
  rw [jacobiSym.pow_left, ← neg_one_mul, jacobiSym.mul_left,
    jacobiSym.sq_one' hc, mul_one, jacobiSym.at_neg_one ho,
    ZMod.χ₄_nat_three_mod_four hM] at he
  nlinarith [sq_nonneg (jacobiSym x M)]

private theorem square_modfour (x : ℤ) : x ^ 2 % 4 = 0 ∨ x ^ 2 % 4 = 1 := by
  rw [pow_two, Int.mul_emod]
  have h0 := Int.emod_nonneg x (by decide : (4 : ℤ) ≠ 0)
  have h4 := Int.emod_lt_of_pos x (by decide : (0 : ℤ) < 4)
  interval_cases (x % 4) <;> decide

private theorem no_sq_eq_lucas_even {t : ℕ} {x : ℤ} (h : L (2 * t) = x ^ 2) : False := by
  have h2 : (2 * (-1 : ℤ) ^ t) % 4 = 2 := by
    rcases Nat.even_or_odd t with he | ho
    · rw [he.neg_one_pow]; decide
    · rw [ho.neg_one_pow]; decide
  have hs := congrArg (fun z : ℤ => z % 4) ((lucas_double t).symm.trans h)
  change (L t ^ 2 - 2 * (-1 : ℤ) ^ t) % 4 = x ^ 2 % 4 at hs
  rw [Int.sub_emod, h2] at hs
  rcases square_modfour (L t) with hz | hz <;> rw [hz] at hs <;> norm_num at hs <;>
    rcases square_modfour x with hx | hx <;> omega

private theorem gcd_lucas_two {t : ℕ} (h : L t % 4 = 3) :
    (2 : ℤ).gcd ((L t).toNat : ℤ) = 1 := by
  apply (Int.gcd_natCast_natCast 2 _).trans
  apply Nat.Coprime.gcd_eq_one
  apply Nat.coprime_two_left.mpr
  rw [Nat.odd_iff]
  have hcast : ((L t).toNat : ℤ) = L t := Int.toNat_of_nonneg (lucas_pos t).le
  have hm : (L t).toNat % 4 = 3 := by
    exact_mod_cast (show (((L t).toNat % 4 : ℕ) : ℤ) = 3 by rw [Int.natCast_mod, hcast]; exact h)
  omega

/-- Cohn's classification of squares in the Lucas sequence. -/
theorem lucas_square_iff (n : ℕ) : (∃ x : ℤ, L n = x ^ 2) ↔ n = 1 ∨ n = 3 := by
  constructor
  · rintro ⟨x, hx⟩
    by_cases hn : Even n
    · obtain ⟨t, ht⟩ := hn
      rw [show n = 2 * t by omega] at hx
      exact (no_sq_eq_lucas_even hx).elim
    by_contra hb
    let b := n % 4
    have hodd : n % 2 = 1 := Nat.odd_iff.mp (Nat.not_even_iff_odd.mp hn)
    have hbase : b = 1 ∨ b = 3 := by dsimp [b]; omega
    let s := n / 4
    have hns : n = b + 4 * s := by dsimp [b, s]; omega
    have hs : 0 < s := by omega
    obtain ⟨t, u, _, hte, hmod, huo, htu⟩ := lucas_shift_decomposition s hs
    have hh := lucas_shift b t u
    rw [hte.neg_one_pow, huo.neg_one_pow, neg_one_mul, ← htu, ← hns, hx] at hh
    have hcast : ((L t).toNat : ℤ) = L t := Int.toNat_of_nonneg (lucas_pos t).le
    have hm : (L t).toNat % 4 = 3 := by
      exact_mod_cast (show (((L t).toNat % 4 : ℕ) : ℤ) = 3 by rw [Int.natCast_mod, hcast]; exact hmod)
    rw [← hcast] at hh
    rcases hbase with h1 | h3
    · rw [h1] at hh
      exact neg_sq_not_sq hm (a := 1) (by simp) (by simpa [L] using hh)
    · rw [h3] at hh
      exact neg_sq_not_sq hm (a := 2) (gcd_lucas_two hmod) (by norm_num [L] at hh ⊢; exact hh)
  · rintro (rfl | rfl)
    · exact ⟨1, by decide⟩
    · exact ⟨2, by decide⟩

private theorem lucas_period (M : ℤ) (P : ℕ)
    (h0 : L P ≡ L 0 [ZMOD M]) (h1 : L (P + 1) ≡ L 1 [ZMOD M]) (n : ℕ) :
    L (n + P) ≡ L n [ZMOD M] := by
  induction n using Nat.twoStepInduction with
  | zero => simpa only [zero_add] using h0
  | one => simpa only [add_comm 1 P] using h1
  | more n h0 h1 =>
    rw [show n + 2 + P = (n + P) + 2 by omega, L, L,
      show n + P + 1 = n + 1 + P by omega]
    exact h1.add h0

private theorem lucas_period_reduce (M : ℤ) {P : ℕ}
    (h0 : L P ≡ L 0 [ZMOD M]) (h1 : L (P + 1) ≡ L 1 [ZMOD M]) (n : ℕ) :
    L n ≡ L (n % P) [ZMOD M] := by
  let m := n % P
  have per (a k : ℕ) : L (a + k * P) ≡ L a [ZMOD M] := by
    induction k with
    | zero => simp
    | succ k h =>
      rw [show a + (k + 1) * P = (a + k * P) + P by ring]
      exact (lucas_period M P h0 h1 _).trans h
  have h := per m (n / P)
  rwa [show m + n / P * P = n by dsimp [m]; rw [mul_comm]; exact Nat.mod_add_div n P] at h

private theorem lucas_mod_three {t : ℕ} (ht : 4 ∣ t) : L t % 3 ≠ 0 := by
  have hm := lucas_period_reduce (P := 8) 3 (by decide) (by decide) t
  change L t % 3 = L (t % 8) % 3 at hm
  obtain ⟨k, hk⟩ := ht
  have hcases : t % 8 = 0 ∨ t % 8 = 4 := by omega
  rcases hcases with h | h <;> rw [h] at hm <;> norm_num [L] at hm <;> omega

private theorem lucas_mod_eight_odd {t : ℕ} (ht : Odd t) :
    L t % 8 ≠ 0 ∧ L t % 8 ≠ 2 := by
  have hm := lucas_period_reduce (P := 12) 8 (by decide) (by decide) t
  change L t % 8 = L (t % 12) % 8 at hm
  have hs := Nat.odd_iff.mp ht
  have hp : t % 12 < 12 := Nat.mod_lt _ (by decide)
  interval_cases h : t % 12 <;> norm_num [L] at hm <;> omega

private theorem two_sq_mod8 (x : ℤ) : (2 * x ^ 2) % 8 = 0 ∨ (2 * x ^ 2) % 8 = 2 := by
  rcases square_modfour x with hz | ho
  · have hm : x ^ 2 ≡ 0 [ZMOD 4] := by simpa [Int.ModEq] using hz
    obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp hm
    left
    have e : 2 * x ^ 2 = 8 * (-k) := by linarith
    simp [e]
  · have hm : x ^ 2 ≡ 1 [ZMOD 4] := by simpa [Int.ModEq] using ho
    obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp hm
    right
    have e : 2 * x ^ 2 = 2 + 8 * (-k) := by linarith
    rw [e]
    omega

private theorem lucas_shift_even_odd (m t u : ℕ) (ht : Even t) (hu : Odd u) :
    L (m + 2 * t * u) ≡ -L m [ZMOD L t] := by
  simpa only [ht.neg_one_pow, hu.neg_one_pow, neg_one_mul] using lucas_shift m t u

private theorem lucas_shift_decomposition_eight (s : ℕ) (hs : 0 < s) :
    ∃ t u : ℕ, 4 ∣ t ∧ Even t ∧ L t % 4 = 3 ∧ Odd u ∧ 8 * s = 2 * t * u := by
  obtain ⟨v, u, _, hv, hm, hu, htu⟩ := lucas_shift_decomposition s hs
  have hv4 : 4 ∣ 2 * v := by
    obtain ⟨w, hw⟩ := hv
    exact ⟨w, by omega⟩
  refine ⟨2 * v, u, hv4, ⟨v, by ring⟩, lucas_double_modfour hv hm, hu, ?_⟩
  calc
    8 * s = 2 * (4 * s) := by ring
    _ = 2 * (2 * v * u) := congrArg (2 * ·) htu
    _ = 2 * (2 * v) * u := by ring

private theorem lucas_nat_mod_four {t : ℕ} (ht : L t % 4 = 3) : (L t).toNat % 4 = 3 := by
  have hcast : ((L t).toNat : ℤ) = L t := Int.toNat_of_nonneg (lucas_pos t).le
  exact_mod_cast (show (((L t).toNat % 4 : ℕ) : ℤ) = 3 by rw [Int.natCast_mod, hcast]; exact ht)

private theorem lucas_gcd_six {t : ℕ} (ht : 4 ∣ t) (hm : L t % 4 = 3) :
    (6 : ℤ).gcd ((L t).toNat : ℤ) = 1 := by
  have hcast : ((L t).toNat : ℤ) = L t := Int.toNat_of_nonneg (lucas_pos t).le
  change ((6 : ℕ) : ℤ).gcd ((L t).toNat : ℤ) = 1
  rw [Int.gcd_natCast_natCast]
  apply Nat.Coprime.gcd_eq_one
  have h2 : (2 : ℕ).Coprime (L t).toNat :=
    Nat.coprime_two_left.mpr <| Nat.odd_iff.mpr <| Nat.odd_of_mod_four_eq_three (lucas_nat_mod_four hm)
  have h3 : (3 : ℕ).Coprime (L t).toNat := by
    apply Nat.prime_three.coprime_iff_not_dvd.mpr
    rw [Nat.dvd_iff_mod_eq_zero]
    intro h
    apply lucas_mod_three ht
    have e := congrArg (fun x : ℕ => (x : ℤ)) h
    simpa [Int.natCast_mod, hcast] using e
  exact h2.mul_left h3

private theorem double_lucas_neg_six_obstruction {n t : ℕ} {x : ℤ}
    (ht : 4 ∣ t) (hm : L t % 4 = 3) (hn : L n ≡ -L 6 [ZMOD L t])
    (hx : L n = 2 * x ^ 2) : False := by
  have hh := hn.mul_left 2
  rw [hx] at hh
  have hcast : ((L t).toNat : ℤ) = L t := Int.toNat_of_nonneg (lucas_pos t).le
  have h : (2 * x) ^ 2 ≡ -((6 : ℤ) ^ 2) [ZMOD ((L t).toNat : ℤ)] := by
    rw [hcast, show (2 * x) ^ 2 = 2 * (2 * x ^ 2) by ring]
    norm_num [L] at hh ⊢
    exact hh
  exact neg_sq_not_sq (lucas_nat_mod_four hm) (lucas_gcd_six ht hm) h

/-- Cohn's classification of Lucas numbers equal to twice a square. -/
theorem lucas_twice_square_iff (n : ℕ) : (∃ x : ℤ, L n = 2 * x ^ 2) ↔ n = 0 ∨ n = 6 := by
  constructor
  · rintro ⟨x, hx⟩
    by_cases hn : Odd n
    · obtain ⟨h0, h2⟩ := lucas_mod_eight_odd hn
      rw [hx] at h0 h2
      exact ((two_sq_mod8 x).elim h0 h2).elim
    by_contra hb
    have hpos : 0 < n := by omega
    have hne : n ≠ 6 := by omega
    have he : n % 2 = 0 := by rw [Nat.odd_iff] at hn; omega
    by_cases h4 : n % 4 = 0
    · let s := n / 4
      have hns : n = 4 * s := by dsimp [s]; omega
      obtain ⟨t, u, _, hte, hm, huo, htu⟩ := lucas_shift_decomposition s (by omega)
      have hh := (lucas_shift_even_odd 0 t u hte huo).mul_left 2
      rw [zero_add, ← htu, ← hns, hx] at hh
      have hcast : ((L t).toNat : ℤ) = L t := Int.toNat_of_nonneg (lucas_pos t).le
      have h : (2 * x) ^ 2 ≡ -((2 : ℤ) ^ 2) [ZMOD ((L t).toNat : ℤ)] := by
        rw [hcast, show (2 * x) ^ 2 = 2 * (2 * x ^ 2) by ring]
        norm_num [L] at hh ⊢
        exact hh
      exact neg_sq_not_sq (lucas_nat_mod_four hm) (gcd_lucas_two hm) h
    rcases (show n % 8 = 2 ∨ n % 8 = 6 by omega) with hn2 | hn6
    · let s := (n + 6) / 8
      have hns : n + 6 = 8 * s := by dsimp [s]; omega
      obtain ⟨t, u, ht, hte, hm, huo, htu⟩ := lucas_shift_decomposition_eight s (by omega)
      have hP : L (n + 6) ≡ -L 0 [ZMOD L t] := by
        rw [hns, htu, ← zero_add (2 * t * u)]
        exact lucas_shift_even_odd 0 t u hte huo
      have hP6 : L (n + 12) ≡ -L 6 [ZMOD L t] := by
        rw [show n + 12 = 6 + (n + 6) by omega, hns, htu]
        exact lucas_shift_even_odd 6 t u hte huo
      have hnL : L n = L 6 * L (n + 6) - L (n + 12) := by
        have h := lucas_trace n 6
        norm_num at h
        linarith
      have hnMod := (hP.mul_left (L 6)).sub hP6
      rw [← hnL, show L 6 * -L 0 - -L 6 = -L 6 by norm_num [L]] at hnMod
      exact double_lucas_neg_six_obstruction ht hm hnMod hx
    · let s := (n - 6) / 8
      have hns : n = 6 + 8 * s := by dsimp [s]; omega
      obtain ⟨t, u, ht, hte, hm, huo, htu⟩ := lucas_shift_decomposition_eight s (by omega)
      have hnMod : L n ≡ -L 6 [ZMOD L t] := by
        rw [hns, htu]
        exact lucas_shift_even_odd 6 t u hte huo
      exact double_lucas_neg_six_obstruction ht hm hnMod hx
  · rintro (rfl | rfl)
    · exact ⟨1, by decide⟩
    · exact ⟨3, by decide⟩

theorem lucas_difference_odd_half_gap (m t : ℕ) (ht : Odd t) :
    L (m + 2 * t) - L m = L t * L (m + t) := by
  have h := lucas_trace m t
  rw [ht.neg_one_pow, neg_one_mul] at h
  linarith

theorem lucas_difference_even_half_gap (m t : ℕ) (ht : Even t) :
    L (m + 2 * t) - L m = 5 * (Nat.fib t : ℤ) * (Nat.fib (m + t) : ℤ) := by
  have hprod : φ ^ t * ψ ^ t = (1 : ℝ) := by
    rw [← mul_pow, Real.goldenRatio_mul_goldenConj, ht.neg_one_pow]
  have hsqrt : (Real.sqrt 5 : ℝ) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  apply Int.cast_injective (α := ℝ)
  push_cast
  rw [lucas_binet, lucas_binet, Real.coe_fib_eq, Real.coe_fib_eq]
  rw [show 2*t = t+t by omega]
  simp only [pow_add]
  field_simp
  linear_combination
    ((φ ^ m + ψ ^ m) * (Real.sqrt 5)^2) * hprod +
    (φ ^ m * φ ^ t * φ ^ t + ψ ^ m * ψ ^ t * ψ ^ t -
      (φ ^ m + ψ ^ m) * φ ^ t * ψ ^ t) * hsqrt

theorem fib_trace (m t : ℕ) :
    (Nat.fib (m + 2 * t) : ℤ) + (-1 : ℤ) ^ t * (Nat.fib m : ℤ) =
      L t * (Nat.fib (m + t) : ℤ) := by
  have hprod : φ ^ t * ψ ^ t = (-1 : ℝ) ^ t := by
    rw [← mul_pow, Real.goldenRatio_mul_goldenConj]
  apply Int.cast_injective (α := ℝ)
  push_cast
  rw [Real.coe_fib_eq, Real.coe_fib_eq, Real.coe_fib_eq, lucas_binet, ← hprod]
  rw [show 2*t = t+t by omega]
  simp only [pow_add, div_eq_mul_inv]
  ring

theorem fib_lucas_double (t : ℕ) : (Nat.fib (2 * t) : ℤ) = L t * (Nat.fib t : ℤ) := by
  simpa using fib_trace 0 t

theorem fib_lucas_pell (t : ℕ) :
    L t ^ 2 - 5 * (Nat.fib t : ℤ) ^ 2 = 4 * (-1 : ℤ) ^ t := by
  have hsqrt : (Real.sqrt 5 : ℝ) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hprod : φ ^ t * ψ ^ t = (-1 : ℝ) ^ t := by
    rw [← mul_pow, Real.goldenRatio_mul_goldenConj]
  apply Int.cast_injective (α := ℝ)
  push_cast
  rw [lucas_binet, Real.coe_fib_eq, ← hprod]
  field_simp
  linear_combination (φ ^ t - ψ ^ t) ^ 2 * hsqrt

theorem lucas_fib_gcd_le_two (t : ℕ) : (L t).toNat.gcd (Nat.fib t) ≤ 2 := by
  let g := (L t).toNat.gcd (Nat.fib t)
  have hcast : ((L t).toNat : ℤ) = L t := Int.toNat_of_nonneg (lucas_pos t).le
  have hL : (g : ℤ) ∣ L t := hcast ▸ Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left _ _)
  have hF : (g : ℤ) ∣ (Nat.fib t : ℤ) := Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right _ _)
  have hd : (g : ℤ) ^ 2 ∣ 4 * (-1 : ℤ) ^ t := by
    rw [← fib_lucas_pell]
    have hL2 : (g : ℤ)^2 ∣ L t ^ 2 := by simpa only [pow_two] using mul_dvd_mul hL hL
    have hF2 : (g : ℤ)^2 ∣ (Nat.fib t : ℤ)^2 := by simpa only [pow_two] using mul_dvd_mul hF hF
    exact hL2.sub (dvd_mul_of_dvd_right hF2 _)
  have h4 : (g : ℤ) ^ 2 ∣ 4 := by
    rcases Nat.even_or_odd t with he | ho
    · simpa only [he.neg_one_pow, mul_one] using hd
    · simpa only [ho.neg_one_pow, mul_neg, mul_one, dvd_neg] using hd
  have h4' : g ^ 2 ∣ (4 : ℕ) := by exact_mod_cast h4
  have hle : g ^ 2 ≤ 4 := Nat.le_of_dvd (by decide) h4'
  by_contra! hgt
  have h : (3 : ℕ) ^ 2 ≤ g ^ 2 := Nat.pow_le_pow_left (by omega) _
  omega

/-- A square product is a common gcd times two square factors. -/
theorem square_product_split {a b x : ℕ} (ha : 0 < a) (h : a * b = x ^ 2) :
    ∃ r s : ℕ, a = a.gcd b * r ^ 2 ∧ b = a.gcd b * s ^ 2 := by
  let d := a.gcd b
  let a' := a / d
  let b' := b / d
  have hd : 0 < d := Nat.gcd_pos_of_pos_left _ ha
  have ha' : d * a' = a := Nat.mul_div_cancel' (Nat.gcd_dvd_left a b)
  have hb' : d * b' = b := Nat.mul_div_cancel' (Nat.gcd_dvd_right a b)
  have hd2 : d ^ 2 ∣ x ^ 2 := by
    use a' * b'
    rw [← h, ← ha', ← hb']
    ring
  obtain ⟨y, hy⟩ := (Nat.pow_dvd_pow_iff (by decide)).mp hd2
  have hprod : a' * b' = y ^ 2 := by
    apply Nat.eq_of_mul_eq_mul_left (pow_pos hd 2)
    calc
      d ^ 2 * (a' * b') = (d * a') * (d * b') := by ring
      _ = x ^ 2 := by rw [ha', hb', h]
      _ = d ^ 2 * y ^ 2 := by rw [hy, mul_pow]
  have hcp : a'.Coprime b' := Nat.coprime_div_gcd_div_gcd hd
  have hunit : IsUnit (gcd a' b') := by
    change IsUnit (a'.gcd b')
    rw [hcp.gcd_eq_one]
    exact isUnit_one
  obtain ⟨r, hr⟩ := exists_eq_pow_of_mul_eq_pow hunit hprod
  have hunit' : IsUnit (gcd b' a') := by simpa only [gcd_comm] using hunit
  have hprod' : b' * a' = y ^ 2 := by rwa [mul_comm]
  obtain ⟨s, hs⟩ := exists_eq_pow_of_mul_eq_pow hunit' hprod'
  exact ⟨r, s, by simpa only [hr] using ha'.symm, by simpa only [hs] using hb'.symm⟩

private theorem fib_shift_even_odd (m t u : ℕ) (ht : Even t) (hu : Odd u) :
    (Nat.fib (m + 2 * t * u) : ℤ) ≡ -(Nat.fib m : ℤ) [ZMOD L t] := by
  simpa only [ht.neg_one_pow, hu.neg_one_pow, neg_one_mul] using
    trace_shift (fun n => (Nat.fib n : ℤ)) t (fun n => fib_trace n t) m u

private theorem fib_not_square_odd {n : ℕ} {x : ℕ} (hn : Odd n) (h1 : n ≠ 1)
    (hx : Nat.fib n = x ^ 2) : False := by
  have hodd : n % 2 = 1 := Nat.odd_iff.mp hn
  by_cases hn4 : n % 4 = 1
  · let s := n / 4
    have hns : n = 1 + 4 * s := by dsimp [s]; omega
    obtain ⟨t, u, _, hte, hm, huo, htu⟩ := lucas_shift_decomposition s (by omega)
    have h := fib_shift_even_odd 1 t u hte huo
    rw [← htu, ← hns, hx] at h
    have hcast : ((L t).toNat : ℤ) = L t := Int.toNat_of_nonneg (lucas_pos t).le
    rw [← hcast] at h
    exact neg_sq_not_sq (lucas_nat_mod_four hm) (a := 1) (by simp) (by simpa using h)
  let s := (n + 1) / 4
  have hns : n + 1 = 4 * s := by dsimp [s]; omega
  obtain ⟨t, u, _, hte, hm, huo, htu⟩ := lucas_shift_decomposition s (by omega)
  have h0 := fib_shift_even_odd 0 t u hte huo
  have h1 := fib_shift_even_odd 1 t u hte huo
  rw [zero_add, ← htu, ← hns] at h0
  rw [← htu, ← hns, show 1 + (n + 1) = n + 2 by omega] at h1
  have h := h1.sub h0
  have hcast : ((L t).toNat : ℤ) = L t := Int.toNat_of_nonneg (lucas_pos t).le
  have hf : (Nat.fib (n + 2) : ℤ) - (Nat.fib (n + 1) : ℤ) = Nat.fib n := by
    rw [Nat.fib_add_two, Nat.cast_add, add_sub_cancel_right]
  rw [hf, hx, ← hcast] at h
  exact neg_sq_not_sq (lucas_nat_mod_four hm) (a := 1) (by simp) (by simpa using h)

private theorem eight_not_square_nat (x : ℕ) : (8 : ℕ) ≠ x ^ 2 := by
  intro h
  by_cases h3 : x < 3
  · interval_cases x <;> norm_num at h
  have hl : (3 : ℕ) ^ 2 ≤ x ^ 2 := Nat.pow_le_pow_left (by omega) _
  omega

/-- Cohn's classification of squares in the Fibonacci sequence. -/
theorem fib_square_iff (n : ℕ) :
    (∃ x : ℕ, Nat.fib n = x ^ 2) ↔ n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 12 := by
  constructor
  · rintro ⟨x, hx⟩
    rcases Nat.even_or_odd n with hn | hn
    · obtain ⟨t, ht⟩ := hn
      have hnt : n = 2 * t := by omega
      by_cases ht0 : t = 0
      · exact Or.inl (by omega)
      let a := (L t).toNat
      let b := Nat.fib t
      have hcast : (a : ℤ) = L t := Int.toNat_of_nonneg (lucas_pos t).le
      have ha : 0 < a := by
        have h := lucas_pos t
        exact_mod_cast (show (0 : ℤ) < (a : ℤ) by rwa [hcast])
      have hab : a * b = x ^ 2 := by
        have h := fib_lucas_double t
        rw [← hnt, hx, ← hcast] at h
        exact_mod_cast h.symm
      have hg0 : 0 < a.gcd b := Nat.gcd_pos_of_pos_left _ ha
      have hg2 : a.gcd b ≤ 2 := lucas_fib_gcd_le_two t
      obtain ⟨r, _, hr, _⟩ := square_product_split ha hab
      by_cases hg1 : a.gcd b = 1
      · have ht13 := (lucas_square_iff t).mp ⟨r, by
          have hr' := congrArg (fun z : ℕ => (z : ℤ)) hr
          simpa [hg1, hcast] using hr'⟩
        rcases ht13 with ht1 | ht3
        · exact Or.inr (Or.inr (Or.inl (by omega)))
        · have hn6 : n = 6 := by omega
          rw [hn6] at hx
          exact (eight_not_square_nat x hx).elim
      have hg : a.gcd b = 2 := by omega
      have ht06 := (lucas_twice_square_iff t).mp ⟨r, by
        have hr' := congrArg (fun z : ℕ => (z : ℤ)) hr
        simpa [hg, hcast] using hr'⟩
      exact Or.inr (Or.inr (Or.inr (by omega)))
    by_cases h1 : n = 1
    · exact Or.inr (Or.inl h1)
    exact (fib_not_square_odd hn h1 hx).elim
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨0, by decide⟩
    · exact ⟨1, by decide⟩
    · exact ⟨1, by decide⟩
    · exact ⟨12, by decide⟩

private theorem lucas_five_not_dvd (t : ℕ) : ¬ (5 : ℤ) ∣ L t := by
  rintro ⟨k, hk⟩
  have he := fib_lucas_pell t
  rw [hk] at he
  have hd : (5 : ℤ) ∣ 4 * (-1 : ℤ)^t := by
    refine ⟨5*k^2 - (Nat.fib t : ℤ)^2, ?_⟩
    linear_combination -he
  rcases Nat.even_or_odd t with ht | ht
  · rw [ht.neg_one_pow, mul_one] at hd
    norm_num at hd
  · rw [ht.neg_one_pow, mul_neg, mul_one, dvd_neg] at hd
    norm_num at hd

private theorem lucas_gcd_five {t : ℕ} : (5 : ℤ).gcd ((L t).toNat : ℤ) = 1 := by
  change ((5 : ℕ) : ℤ).gcd ((L t).toNat : ℤ) = 1
  rw [Int.gcd_natCast_natCast]
  apply Nat.Coprime.gcd_eq_one
  apply Nat.prime_five.coprime_iff_not_dvd.mpr
  intro hd
  have hcast : ((L t).toNat : ℤ) = L t := Int.toNat_of_nonneg (lucas_pos t).le
  exact lucas_five_not_dvd t (hcast ▸ Int.natCast_dvd_natCast.mpr hd)

private theorem fib_five_sq_odd {n : ℕ} {x : ℕ} (hn : Odd n) (h5 : n ≠ 5)
    (hx : Nat.fib n = 5 * x ^ 2) : False := by
  have hodd : n % 2 = 1 := Nat.odd_iff.mp hn
  have hn1 : n ≠ 1 := by
    intro he
    rw [he] at hx
    have d : 5 ∣ Nat.fib 1 := ⟨x^2, hx⟩
    norm_num at d
  have obstruct {t : ℕ} (hm : L t % 4 = 3)
      (hf : (Nat.fib n : ℤ) ≡ -(Nat.fib 5 : ℤ) [ZMOD L t]) : False := by
    have h := hf.mul_left 5
    rw [hx] at h
    have hcast : ((L t).toNat : ℤ) = L t := Int.toNat_of_nonneg (lucas_pos t).le
    rw [← hcast] at h
    apply neg_sq_not_sq (lucas_nat_mod_four hm) lucas_gcd_five (x := 5 * (x : ℤ))
    norm_num [mul_pow, Nat.fib] at h ⊢
    convert h using 1
    ring
  by_cases hn4 : n % 4 = 1
  · let s := (n - 5) / 4
    have hns : n = 5 + 4 * s := by dsimp [s]; omega
    obtain ⟨t, u, _, hte, hm, huo, htu⟩ := lucas_shift_decomposition s (by omega)
    have h := fib_shift_even_odd 5 t u hte huo
    rw [← htu, ← hns] at h
    exact obstruct hm h
  let s := (n + 5) / 4
  have hns : n + 5 = 4 * s := by dsimp [s]; omega
  obtain ⟨t, u, _, hte, hm, huo, htu⟩ := lucas_shift_decomposition s (by omega)
  have hP := fib_shift_even_odd 0 t u hte huo
  have hP5 := fib_shift_even_odd 5 t u hte huo
  rw [zero_add, ← htu, ← hns] at hP
  rw [← htu, ← hns, show 5 + (n + 5) = n + 10 by omega] at hP5
  have hnF : (Nat.fib n : ℤ) =
      (Nat.fib (n + 10) : ℤ) - L 5 * (Nat.fib (n + 5) : ℤ) := by
    have h := fib_trace n 5
    norm_num at h
    linarith
  have hnMod := hP5.sub (hP.mul_left (L 5))
  rw [← hnF, show -(Nat.fib 5 : ℤ) - L 5 * -(Nat.fib 0 : ℤ) = -(Nat.fib 5 : ℤ) by simp] at hnMod
  exact obstruct hm hnMod

private theorem prime_weighted_square_coprime {p a b x : ℕ} (hp : p.Prime)
    (ha : 0 < a) (hc : a.Coprime b) (he : p * (a * b) = x ^ 2) :
    (∃ r s : ℕ, a = p * r ^ 2 ∧ b = s ^ 2) ∨
      (∃ r s : ℕ, a = r ^ 2 ∧ b = p * s ^ 2) := by
  have hx : p ∣ x := hp.dvd_of_dvd_pow (he ▸ dvd_mul_right _ _)
  obtain ⟨y, hy⟩ := hx
  have hab : a * b = p * y ^ 2 := by
    apply Nat.eq_of_mul_eq_mul_left hp.pos
    calc
      p * (a * b) = x ^ 2 := he
      _ = p * (p * y ^ 2) := by rw [hy]; ring
  have hpa : p ∣ a * b := hab ▸ dvd_mul_right _ _
  rcases hp.dvd_mul.mp hpa with h | h
  · obtain ⟨w, hw⟩ := h
    have hwb : w * b = y ^ 2 := by
      apply Nat.eq_of_mul_eq_mul_left hp.pos
      rw [← mul_assoc, ← hw, hab]
    have hwpos : 0 < w := by by_contra! hz; simp [show w = 0 by omega] at hw; omega
    have hcp : w.Coprime b := hc.coprime_dvd_left ⟨p, by simpa [mul_comm] using hw⟩
    obtain ⟨r, s, hr, hs⟩ := square_product_split hwpos hwb
    rw [hcp.gcd_eq_one, one_mul] at hr hs
    exact Or.inl ⟨r, s, hw.trans (congrArg (p * ·) hr), hs⟩
  · obtain ⟨w, hw⟩ := h
    have haw : a * w = y ^ 2 := by
      apply Nat.eq_of_mul_eq_mul_left hp.pos
      rw [← hab, hw]
      ring
    have hcp : a.Coprime w := hc.coprime_dvd_right ⟨p, by simpa [mul_comm] using hw⟩
    obtain ⟨r, s, hr, hs⟩ := square_product_split ha haw
    rw [hcp.gcd_eq_one, one_mul] at hr hs
    exact Or.inr ⟨r, s, hr, hw.trans (congrArg (p * ·) hs)⟩

theorem prime_weighted_square_split {p a b x : ℕ} (hp : p.Prime)
    (ha : 0 < a) (he : p * (a * b) = x ^ 2) :
    (∃ r s : ℕ, a = a.gcd b * (p * r ^ 2) ∧ b = a.gcd b * s ^ 2) ∨
      (∃ r s : ℕ, a = a.gcd b * r ^ 2 ∧ b = a.gcd b * (p * s ^ 2)) := by
  let d := a.gcd b
  let a' := a / d
  let b' := b / d
  have hd : 0 < d := Nat.gcd_pos_of_pos_left _ ha
  have ha' : d * a' = a := Nat.mul_div_cancel' (Nat.gcd_dvd_left a b)
  have hb' : d * b' = b := Nat.mul_div_cancel' (Nat.gcd_dvd_right a b)
  have hd2 : d ^ 2 ∣ x ^ 2 := by
    use p * (a' * b')
    rw [← he, ← ha', ← hb']
    ring
  obtain ⟨y, hy⟩ := (Nat.pow_dvd_pow_iff (by decide)).mp hd2
  have hprod : p * (a' * b') = y ^ 2 := by
    apply Nat.eq_of_mul_eq_mul_left (pow_pos hd 2)
    calc
      d ^ 2 * (p * (a' * b')) = p * ((d * a') * (d * b')) := by ring
      _ = x ^ 2 := by rw [ha', hb', he]
      _ = d ^ 2 * y ^ 2 := by rw [hy, mul_pow]
  have hcp : a'.Coprime b' := Nat.coprime_div_gcd_div_gcd hd
  have hap : 0 < a' := by
    by_contra! h
    have hz : a' = 0 := Nat.eq_zero_of_le_zero h
    rw [hz, mul_zero] at ha'
    omega
  rcases prime_weighted_square_coprime hp hap hcp hprod with ⟨r, s, hr, hs⟩ | ⟨r, s, hr, hs⟩
  · exact Or.inl ⟨r, s, by simpa only [hr] using ha'.symm, by simpa only [hs] using hb'.symm⟩
  · exact Or.inr ⟨r, s, by simpa only [hr] using ha'.symm, by simpa only [hs] using hb'.symm⟩

theorem fib_five_square_iff (n : ℕ) :
    (∃ x : ℕ, Nat.fib n = 5 * x ^ 2) ↔ n = 0 ∨ n = 5 := by
  constructor
  · rintro ⟨x, hx⟩
    rcases Nat.even_or_odd n with hn | hn
    · obtain ⟨t, ht⟩ := hn
      have hnt : n = 2 * t := by omega
      by_cases ht0 : t = 0
      · exact Or.inl (by omega)
      let a := (L t).toNat
      let b := Nat.fib t
      have hcast : (a : ℤ) = L t := Int.toNat_of_nonneg (lucas_pos t).le
      have ha : 0 < a := by
        exact_mod_cast (show (0 : ℤ) < (a : ℤ) by rw [hcast]; exact lucas_pos t)
      have hab : a * b = 5 * x ^ 2 := by
        have h := fib_lucas_double t
        rw [← hnt, hx, ← hcast] at h
        exact_mod_cast h.symm
      have hweighted : 5 * (a * b) = (5 * x)^2 := by rw [hab]; ring
      have hn5 : 5 ∣ Nat.fib n := ⟨x^2, hx⟩
      rcases prime_weighted_square_split Nat.prime_five ha hweighted with
        ⟨r, _, hr, _⟩ | ⟨r, _, hr, _⟩
      · have hd : 5 ∣ a := ⟨a.gcd b * r ^ 2, hr.trans (by ring)⟩
        exact (lucas_five_not_dvd t (hcast ▸ Int.natCast_dvd_natCast.mpr hd)).elim
      have hg0 : 0 < a.gcd b := Nat.gcd_pos_of_pos_left _ ha
      have hg2 : a.gcd b ≤ 2 := lucas_fib_gcd_le_two t
      have hrt : t = 1 ∨ t = 3 ∨ t = 6 := by
        by_cases hg1 : a.gcd b = 1
        · have e := (lucas_square_iff t).mp ⟨r, by
            have hh := congrArg (fun z : ℕ => (z : ℤ)) hr
            simpa [hg1, hcast] using hh⟩
          tauto
        have hg1 : a.gcd b = 2 := by omega
        have e := (lucas_twice_square_iff t).mp ⟨r, by
          have hh := congrArg (fun z : ℕ => (z : ℤ)) hr
          simpa [hg1, hcast] using hh⟩
        omega
      rcases hrt with rfl | rfl | rfl <;> rw [hnt] at hn5 <;>
        norm_num [Nat.fib] at hn5
    by_cases h5 : n = 5
    · exact Or.inr h5
    exact (fib_five_sq_odd hn h5 hx).elim
  · rintro (rfl | rfl)
    · exact ⟨0, by decide⟩
    · exact ⟨1, by decide⟩

private theorem lucasNat_pos (n : ℕ) : 0 < (L n).toNat := by
  exact_mod_cast (show (0 : ℤ) < ((L n).toNat : ℤ) by
    rw [Int.toNat_of_nonneg (lucas_pos n).le]
    exact lucas_pos n)

private theorem lucasNat_fib_double (n : ℕ) :
    Nat.fib (2*n) = (L n).toNat * Nat.fib n := by
  have h := fib_lucas_double n
  rw [← Int.toNat_of_nonneg (lucas_pos n).le] at h
  exact_mod_cast h

private theorem lucas_common_divides_fib {i j D : ℕ} (hi : D ∣ (L i).toNat)
    (hj : D ∣ (L j).toNat) : D ∣ Nat.fib (2 * i.gcd j) := by
  rw [← Nat.gcd_mul_left, Nat.fib_gcd, lucasNat_fib_double, lucasNat_fib_double]
  exact Nat.dvd_gcd (hi.trans (dvd_mul_right _ _)) (hj.trans (dvd_mul_right _ _))

theorem lucas_gcd_odd_even {i j : ℕ} (hi : Odd i) (hj : Even j) :
    (L i).toNat.gcd (L j).toNat ≤ 2 := by
  let d := i.gcd j
  let D := (L i).toNat.gcd (L j).toNat
  have hD : D ∣ Nat.fib (2*d) :=
    lucas_common_divides_fib (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
  have hodd : Odd d := by
    rw [Nat.odd_iff]
    by_contra! h
    have h2d : 2 ∣ d := by rw [Nat.dvd_iff_mod_eq_zero]; omega
    exact (Nat.not_even_iff_odd.mpr hi) (even_iff_two_dvd.mpr (h2d.trans (Nat.gcd_dvd_left _ _)))
  have hcp : (2 : ℕ).Coprime d := Nat.coprime_two_left.mpr hodd
  have hdj : 2*d ∣ j :=
    hcp.mul_dvd_of_dvd_of_dvd (even_iff_two_dvd.mp hj) (Nat.gcd_dvd_right _ _)
  have hf : D ∣ Nat.fib j := hD.trans (Nat.fib_dvd _ _ hdj)
  have hg : D ∣ (L j).toNat.gcd (Nat.fib j) := Nat.dvd_gcd (Nat.gcd_dvd_right _ _) hf
  exact (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ (lucasNat_pos j)) hg).trans
    (lucas_fib_gcd_le_two j)

private theorem lucas_mod_two (t : ℕ) : L t % 2 = 0 ↔ 3 ∣ t := by
  have hm := lucas_period_reduce (P := 3) 2 (by decide) (by decide) t
  change L t % 2 = L (t % 3) % 2 at hm
  rw [Nat.dvd_iff_mod_eq_zero]
  have hb : t % 3 < 3 := Nat.mod_lt _ (by decide)
  interval_cases ht : t % 3 <;> norm_num [L] at hm ⊢ <;> omega

private theorem lucas_even_at_odd_mod8 {t : ℕ} (hodd : Odd t) (hdiv : 3 ∣ t) :
    L t % 8 = 4 := by
  have hm := lucas_period_reduce (P := 12) 8 (by decide) (by decide) t
  change L t % 8 = L (t % 12) % 8 at hm
  have ho := Nat.odd_iff.mp hodd
  have ht := Nat.dvd_iff_mod_eq_zero.mp hdiv
  have hv : t % 12 = 3 ∨ t % 12 = 9 := by omega
  rcases hv with h | h <;> rw [h] at hm <;> norm_num [L] at hm <;> omega

private theorem lucas_odd_mul_dvd (d r : ℕ) (hr : Odd r) : (L d).toNat ∣ (L (d*r)).toNat := by
  obtain ⟨k, hk⟩ := hr
  have h := lucas_shift d d k
  rw [show d + 2*d*k = d*r by rw [hk]; ring] at h
  have hz : (-((-1 : ℤ)^d))^k * L d ≡ 0 [ZMOD L d] :=
    Int.modEq_zero_iff_dvd.mpr (dvd_mul_left _ _)
  have hdv := Int.modEq_zero_iff_dvd.mp (h.trans hz)
  rw [← Int.toNat_of_nonneg (lucas_pos d).le, ← Int.toNat_of_nonneg (lucas_pos (d*r)).le] at hdv
  exact_mod_cast hdv

theorem lucas_gcd_both_odd {i j : ℕ} (hi : Odd i) (hj : Odd j) :
    (L i).toNat.gcd (L j).toNat = (L (i.gcd j)).toNat := by
  let d := i.gcd j
  let D := (L i).toNat.gcd (L j).toNat
  obtain ⟨ri, hri⟩ : d ∣ i := Nat.gcd_dvd_left _ _
  obtain ⟨rj, hrj⟩ : d ∣ j := Nat.gcd_dvd_right _ _
  have hriOdd : Odd ri := (Nat.odd_mul.mp (hri ▸ hi)).2
  have hrjOdd : Odd rj := (Nat.odd_mul.mp (hrj ▸ hj)).2
  have hdOdd : Odd d := (Nat.odd_mul.mp (hri ▸ hi)).1
  have hdiv : (L d).toNat ∣ D := Nat.dvd_gcd
    (by simpa only [← hri] using lucas_odd_mul_dvd d ri hriOdd)
    (by simpa only [← hrj] using lucas_odd_mul_dvd d rj hrjOdd)
  obtain ⟨k, hk⟩ := hdiv
  have hD : D ∣ Nat.fib (2*d) :=
    lucas_common_divides_fib (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
  rw [hk, lucasNat_fib_double] at hD
  have hkf : k ∣ Nat.fib d := Nat.dvd_of_mul_dvd_mul_left (lucasNat_pos d) hD
  have hkD : k ∣ D := hk ▸ dvd_mul_left _ _
  have hki : k ∣ (L i).toNat := hkD.trans (Nat.gcd_dvd_left _ _)
  have hkj : k ∣ (L j).toNat := hkD.trans (Nat.gcd_dvd_right _ _)
  have hf : k ∣ Nat.fib i := hkf.trans (Nat.fib_dvd _ _ ⟨ri, hri⟩)
  have hk2 : k ≤ 2 :=
    (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ (lucasNat_pos i)) (Nat.dvd_gcd hki hf)).trans
      (lucas_fib_gcd_le_two i)
  have hDpos : 0 < D := Nat.gcd_pos_of_pos_left _ (lucasNat_pos i)
  have hk0 : k ≠ 0 := by intro h; rw [h, mul_zero] at hk; omega
  have hk1 : k = 1 := by
    by_contra hb
    have hk2' : k = 2 := by omega
    rw [hk2'] at hki hkj hk
    have hd3 : 3 ∣ d := by
      apply Nat.dvd_gcd
      · apply (lucas_mod_two _).mp
        have h : (2 : ℤ) ∣ L i := by
          rw [← Int.toNat_of_nonneg (lucas_pos i).le]
          exact_mod_cast hki
        exact Int.dvd_iff_emod_eq_zero.mp h
      · apply (lucas_mod_two _).mp
        have h : (2 : ℤ) ∣ L j := by
          rw [← Int.toNat_of_nonneg (lucas_pos j).le]
          exact_mod_cast hkj
        exact Int.dvd_iff_emod_eq_zero.mp h
    have hdi : 3 ∣ i := hd3.trans ⟨ri,hri⟩
    have he := lucas_even_at_odd_mod8 hi hdi
    have hd8 := lucas_even_at_odd_mod8 hdOdd hd3
    have h4 : 4 ∣ (L d).toNat := by
      have hh : (4 : ℤ) ∣ L d := by
        apply Int.dvd_iff_emod_eq_zero.mpr
        omega
      rw [← Int.toNat_of_nonneg (lucas_pos d).le] at hh
      exact_mod_cast hh
    have h8 : 8 ∣ D := by
      obtain ⟨l, hl⟩ := h4
      exact ⟨l, by rw [hk, hl]; ring⟩
    have hi8 : 8 ∣ (L i).toNat := h8.trans (Nat.gcd_dvd_left _ _)
    have hI : (8 : ℤ) ∣ L i := by
      rw [← Int.toNat_of_nonneg (lucas_pos i).le]
      exact_mod_cast hi8
    exact (by omega : ¬ L i % 8 = 0) (Int.dvd_iff_emod_eq_zero.mp hI)
  simpa only [hk1, mul_one] using hk

private theorem lucas_shift_index_coprime {d t : ℕ}
    (hd : Odd d) (ht : Even t) (hmod : L t % 4 = 3) : (L t).gcd (L d) = 1 := by
  let g := (L d).toNat.gcd (L t).toNat
  have hpos : 0 < g := Nat.gcd_pos_of_pos_left _ (lucasNat_pos d)
  have hle : g ≤ 2 := lucas_gcd_odd_even hd ht
  have hgo : g ≠ 2 := by
    intro he
    have hg : g ∣ (L t).toNat := Nat.gcd_dvd_right _ _
    rw [he, Nat.dvd_iff_mod_eq_zero] at hg
    have ho := Nat.odd_of_mod_four_eq_three (lucas_nat_mod_four hmod)
    omega
  have he : g = 1 := by omega
  rw [← Int.toNat_of_nonneg (lucas_pos t).le, ← Int.toNat_of_nonneg (lucas_pos d).le,
    Int.gcd_comm, Int.gcd_natCast_natCast]
  exact he

private theorem lucas_triple_odd {d : ℕ} (hd : Odd d) :
    L (3*d) = L d * (L d ^ 2 + 3) := by
  have htrace := lucas_trace d d
  rw [show d+2*d=3*d by omega, show d+d=2*d by omega,
    hd.neg_one_pow, neg_one_mul, lucas_double, hd.neg_one_pow] at htrace
  linear_combination htrace

private theorem lucas_mod16_at_odd_three {d : ℕ} (hd : d % 12 = 3 ∨ d % 12 = 9) :
    L d % 16 = if d % 12 = 3 then 4 else 12 := by
  have hm := lucas_period_reduce (P := 24) 16 (by decide) (by decide) d
  change L d % 16 = L (d % 24) % 16 at hm
  have hb : d % 24 < 24 := Nat.mod_lt _ (by decide)
  interval_cases h : d % 24 <;> norm_num [L] at hm <;> split <;> omega

private theorem square_mod16 (z : ℤ) :
    z^2 % 16 = 0 ∨ z^2 % 16 = 1 ∨ z^2 % 16 = 4 ∨ z^2 % 16 = 9 := by
  rw [pow_two, Int.mul_emod]
  have h0 := Int.emod_nonneg z (by decide : (16 : ℤ) ≠ 0)
  have h16 := Int.emod_lt_of_pos z (by decide : (0 : ℤ) < 16)
  interval_cases (z % 16) <;> decide

private theorem lucas_even_base_ratio_not_three {d r : ℕ} {x : ℤ}
    (hd : Odd d) (he : L d % 2 = 0) (hr : r % 4 = 3)
    (hx : L (d*r) = L d*x^2) : False := by
  have ht := Nat.dvd_iff_mod_eq_zero.mp ((lucas_mod_two d).mp he)
  have ho := Nat.odd_iff.mp hd
  have hc : d % 12 = 3 ∨ d % 12 = 9 := by omega
  have hrc : r % 12 = 3 ∨ r % 12 = 7 ∨ r % 12 = 11 := by omega
  have hd3 : d % 12 = 3 → d*r % 12 = 9 := by
    intro h
    rw [Nat.mul_mod, h]
    rcases hrc with h | h | h <;> rw [h]
  have hd9 : d % 12 = 9 → d*r % 12 = 3 := by
    intro h
    rw [Nat.mul_mod, h]
    rcases hrc with h | h | h <;> rw [h]
  have hm := congrArg (fun z : ℤ => z % 16) hx
  change L (d*r) % 16 = (L d*x^2) % 16 at hm
  rw [Int.mul_emod] at hm
  rcases hc with h3 | h9
  · have hc3 := lucas_mod16_at_odd_three (Or.inl h3)
    have hc9 := lucas_mod16_at_odd_three (Or.inr (hd3 h3))
    rw [if_pos h3] at hc3
    rw [if_neg (by omega)] at hc9
    rw [hc3, hc9] at hm
    rcases square_mod16 x with h | h | h | h <;> rw [h] at hm <;> norm_num at hm
  · have hc9 := lucas_mod16_at_odd_three (Or.inr h9)
    have hc3 := lucas_mod16_at_odd_three (Or.inl (hd9 h9))
    rw [if_neg (by omega)] at hc9
    rw [if_pos (hd9 h9)] at hc3
    rw [hc9, hc3] at hm
    rcases square_mod16 x with h | h | h | h <;> rw [h] at hm <;> norm_num at hm

private theorem shift_decompose_powtwo (s : ℕ) (hs : 0 < s) :
    ∃ k u : ℕ, Odd u ∧ 4*s = 2*2^(k+1)*u := by
  induction s using Nat.strong_induction_on with
  | h s ih =>
    by_cases hodd : Odd s
    · exact ⟨0, s, hodd, by ring⟩
    have hs2 : s = 2*(s/2) := by rw [Nat.odd_iff] at hodd; omega
    obtain ⟨k, u, hu, h⟩ := ih (s/2) (by omega) (by omega)
    refine ⟨k+1, u, hu, ?_⟩
    calc
      4*s = 2*(4*(s/2)) := by omega
      _ = 2*(2*2^(k+1)*u) := congrArg (2*·) h
      _ = _ := by rw [pow_succ]; ring

private theorem odd_square_plus_three {P : ℤ} (hP : P % 2 = 1) :
    ∃ B : ℕ, Odd B ∧ P^2 + 3 = 4 * (B : ℤ) := by
  have h8 : (P^2 + 3) % 8 = 4 := by
    rw [Int.add_emod, pow_two, Int.mul_emod]
    have h0 := Int.emod_nonneg P (by decide : (8 : ℤ) ≠ 0)
    have hlt := Int.emod_lt_of_pos P (by decide : (0 : ℤ) < 8)
    interval_cases h : P % 8 <;> norm_num <;> omega
  let B := ((P^2+3)/4).toNat
  have hBcast : (B : ℤ) = (P^2+3)/4 := Int.toNat_of_nonneg (by positivity)
  have hP4 : P^2+3 = 4*(B:ℤ) := by rw [hBcast]; omega
  have hBo : B % 2 = 1 := by
    have he : (B : ℤ) % 2 = 1 := by rw [hBcast]; omega
    exact_mod_cast (show ((B%2 : ℕ) : ℤ) = 1 by rw [Int.natCast_mod]; exact he)
  exact ⟨B, Nat.odd_iff.mpr hBo, hP4⟩

private theorem lucas_scaled_powtwo_mod {d B : ℕ} (hd : Odd d) (hP : L d % 2 = 1)
    (hB : L d ^ 2 + 3 = 4 * (B : ℤ)) (k : ℕ) :
    L (d*2^(k+1)) % 4 = 3 ∧ L (d*2^(k+1)) ≡ -1 [ZMOD (B : ℤ)] := by
  induction k with
  | zero =>
    have hd2 : L (d*2^(0+1)) = L d ^ 2 + 2 := by
      rw [show d*2^(0+1) = 2*d by ring, lucas_double, hd.neg_one_pow]
      ring
    rw [hd2]
    constructor
    · have hsq := square_modfour (L d)
      have he : L d ^ 2 % 2 = 1 := by rw [pow_two, Int.mul_emod, hP]; decide
      omega
    · apply Int.modEq_iff_dvd.mpr
      refine ⟨-4, ?_⟩
      linear_combination -hB
  | succ k ih =>
    let t := d*2^(k+1)
    have he : Even t := by
      have hh : t = (d*2^k)+(d*2^k) := by dsimp [t]; rw [pow_succ]; ring
      exact ⟨d*2^k, hh⟩
    rw [show d*2^(k+1+1) = 2*t by dsimp [t]; rw [pow_succ]; ring]
    refine ⟨lucas_double_modfour he ih.1, ?_⟩
    rw [lucas_double, he.neg_one_pow, mul_one]
    have hh := (ih.2.pow 2).sub (Int.ModEq.refl (n := (B:ℤ)) 2)
    norm_num at hh
    exact hh

private theorem lucas_jacobi_four_factor {d t B : ℕ}
    (hB : Odd B) (hB4 : L d^2 + 3 = 4 * (B : ℤ))
    (hM4 : L t % 4 = 3) (hMneg : L t ≡ -1 [ZMOD (B : ℤ)]) :
    jacobiSym (L d ^ 2 + 3) (L t).toNat = 1 := by
  let M := (L t).toNat
  have hMcast : (M : ℤ) = L t := Int.toNat_of_nonneg (lucas_pos t).le
  have hMc : M % 4 = 3 := lucas_nat_mod_four hM4
  have hMo : Odd M := Nat.odd_iff.mpr (Nat.odd_of_mod_four_eq_three hMc)
  have hMB : jacobiSym (M : ℤ) B = jacobiSym (-1) B := by
    rw [hMcast]
    exact jacobiSym.mod_left' hMneg
  have hJ : jacobiSym (B : ℤ) M = 1 := by
    have ho := Nat.odd_iff.mp hB
    by_cases h1 : B % 4 = 1
    · rw [jacobiSym.quadratic_reciprocity_one_mod_four h1 hMo, hMB,
        jacobiSym.at_neg_one hB, ZMod.χ₄_nat_one_mod_four h1]
    have h3 : B % 4 = 3 := by omega
    rw [jacobiSym.quadratic_reciprocity_three_mod_four h3 hMc, hMB,
      jacobiSym.at_neg_one hB, ZMod.χ₄_nat_three_mod_four h3, neg_neg]
  have h4 : jacobiSym 4 M = 1 := by
    have h := jacobiSym.sq_one' (gcd_lucas_two hM4)
    norm_num at h
    exact h
  rw [hB4, jacobiSym.mul_left]
  change jacobiSym 4 M * jacobiSym (B : ℤ) M = 1
  rw [h4, hJ, mul_one]

private theorem lucas_three_shift_obstruction {d r : ℕ} {x : ℤ}
    (hd : Odd d) (hr : r % 4 = 3) (hr3 : 3 < r)
    (hP : L d % 2 = 1) (hx : L (d*r) = L d*x^2) : False := by
  obtain ⟨B, hBo, hB⟩ := odd_square_plus_three hP
  let s := (r-3)/4
  have hrs : r = 3+4*s := by dsimp [s]; omega
  obtain ⟨k, u, hu, hku⟩ := shift_decompose_powtwo s (by omega)
  let t := d*2^(k+1)
  have htEven : Even t := by
    have hh : t = d*2^k + d*2^k := by dsimp [t]; rw [pow_succ]; ring
    exact ⟨d*2^k, hh⟩
  have ht := lucas_scaled_powtwo_mod hd hP hB k
  change L t % 4 = 3 ∧ L t ≡ -1 [ZMOD (B : ℤ)] at ht
  have hmod := lucas_shift_even_odd (3*d) t u htEven hu
  have he : d*r = 3*d + 2*t*u := by
    rw [hrs, hku]
    dsimp [t]
    ring
  rw [← he, hx, lucas_triple_odd hd, neg_mul_eq_mul_neg] at hmod
  have hc := Int.ModEq.cancel_left_div_gcd (lucas_pos t) hmod
  rw [lucas_shift_index_coprime hd htEven ht.1, Int.natCast_one, Int.ediv_one] at hc
  let M := (L t).toNat
  have hMcast : (M : ℤ) = L t := Int.toNat_of_nonneg (lucas_pos t).le
  rw [← hMcast] at hc
  have hJ := jacobiSym.mod_left' hc
  have hM4 := lucas_nat_mod_four ht.1
  have hMo : Odd M := Nat.odd_iff.mpr (Nat.odd_of_mod_four_eq_three hM4)
  have hJL := lucas_jacobi_four_factor hBo hB ht.1 ht.2
  rw [jacobiSym.pow_left, ← neg_one_mul, jacobiSym.mul_left,
    jacobiSym.at_neg_one hMo, ZMod.χ₄_nat_three_mod_four hM4, hJL, mul_one] at hJ
  nlinarith [sq_nonneg (jacobiSym x M)]

private theorem lucas_ge_three {d : ℕ} (hd : 2 ≤ d) : 3 ≤ L d := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hd
  rw [hk, add_comm 2 k]
  clear hk hd d
  induction k with
  | zero => decide
  | succ k ih =>
    rw [L, show k+1+1 = k+2 by omega]
    have hpos := lucas_pos (k+1)
    omega

/-- A square quotient of two Lucas numbers with odd index and odd index quotient. -/
theorem lucas_odd_square_ratio {d r : ℕ} (hd : Odd d) (hr : Odd r) {x : ℤ}
    (hx : L (d*r) = L d * x^2) : r = 1 ∨ (d = 1 ∧ r = 3) := by
  by_cases hr1 : r = 1
  · exact Or.inl hr1
  have hrOdd := Nat.odd_iff.mp hr
  by_cases hr4 : r % 4 = 1
  · let s := r/4
    have hrs : r = 1 + 4*s := by dsimp [s]; omega
    obtain ⟨k, u, hu, hku⟩ := shift_decompose_powtwo s (by omega)
    let t := 2^(k+1)
    have htEven : Even t := by
      have h : t = 2^k+2^k := by dsimp [t]; rw [pow_succ]; ring
      exact ⟨2^k, h⟩
    have ht4 : L t % 4 = 3 := by
      have hh := (lucas_scaled_powtwo_mod (d := 1) (B := 1)
        (by decide) (by decide) (by decide) k).1
      simpa only [one_mul] using hh
    let u' := d*u
    have hOdd : Odd u' := hd.mul hu
    have he : d*r = d+2*t*u' := by
      rw [hrs,hku]
      dsimp [t,u']
      ring
    have h := lucas_shift_even_odd d t u' htEven hOdd
    rw [← he, hx, show -L d = L d * (-1) by ring] at h
    have hcancel := Int.ModEq.cancel_left_div_gcd (lucas_pos t) h
    rw [lucas_shift_index_coprime hd htEven ht4, Int.natCast_one, Int.ediv_one] at hcancel
    have hcast : ((L t).toNat : ℤ) = L t := Int.toNat_of_nonneg (lucas_pos t).le
    rw [← hcast] at hcancel
    exact (neg_sq_not_sq (lucas_nat_mod_four ht4) (a := 1) (by simp)
      (by simpa using hcancel)).elim
  have hr3 : r % 4 = 3 := by omega
  by_cases hr3' : r = 3
  · subst r
    rw [show d*3 = 3*d by ring, lucas_triple_odd hd] at hx
    have hpos := lucas_pos d
    have hs : L d^2+3 = x^2 := mul_left_cancel₀ hpos.ne' hx
    have hd1 : d = 1 := by
      by_contra hn
      have hd2 : 2 ≤ d := by have := Nat.odd_iff.mp hd; omega
      have h3 := lucas_ge_three hd2
      have hxabs : x.natAbs ^ 2 = (L d).toNat ^ 2 + 3 := by
        have hcast := Int.toNat_of_nonneg hpos.le
        exact_mod_cast (show ((x.natAbs:ℤ)^2) = ((L d).toNat:ℤ)^2 + 3 by
          rw [hcast, Int.natCast_natAbs, sq_abs]
          exact hs.symm)
      have hl : 3 ≤ (L d).toNat := by
        exact_mod_cast (show (3:ℤ) ≤ ((L d).toNat:ℤ) by rwa [Int.toNat_of_nonneg hpos.le])
      by_cases hle : x.natAbs ≤ (L d).toNat
      · have ht := Nat.pow_le_pow_left hle 2
        omega
      · have ht := Nat.pow_le_pow_left (show (L d).toNat+1 ≤ x.natAbs by omega) 2
        nlinarith
    exact Or.inr ⟨hd1,rfl⟩
  by_cases hP : L d % 2 = 1
  · exact (lucas_three_shift_obstruction hd hr3 (by omega) hP hx).elim
  exact (lucas_even_base_ratio_not_three hd (by omega) hr3 hx).elim

private theorem lucasNat_to_int_square {i d w : ℕ}
    (h : (L i).toNat = (L d).toNat * w^2) : L i = L d * (w : ℤ)^2 := by
  have hh := congrArg (fun x : ℕ => (x : ℤ)) h
  push_cast at hh
  rwa [Int.toNat_of_nonneg (lucas_pos i).le, Int.toNat_of_nonneg (lucas_pos d).le] at hh

/-- All square Lucas differences with an odd half-gap. -/
theorem lucas_difference_odd_half_gap_square_iff (m t : ℕ) (ht : Odd t) :
    (∃ x : ℤ, L (m+2*t) - L m = x^2) ↔ m = 0 ∨ (m = 2 ∧ t = 1) := by
  constructor
  · rintro ⟨x, hx⟩
    rw [lucas_difference_odd_half_gap m t ht] at hx
    let a := (L t).toNat
    let b := (L (m+t)).toNat
    have hprod : a*b = x.natAbs^2 := by
      have hA : (a:ℤ) = L t := Int.toNat_of_nonneg (lucas_pos t).le
      have hB : (b:ℤ) = L (m+t) := Int.toNat_of_nonneg (lucas_pos (m+t)).le
      exact_mod_cast (show (a:ℤ)*(b:ℤ) = (x.natAbs:ℤ)^2 by
        rw [hA, hB, Int.natCast_natAbs, sq_abs]
        exact hx)
    obtain ⟨y,z,hy,hz⟩ := square_product_split (lucasNat_pos t) hprod
    rcases Nat.even_or_odd (m+t) with he | ho
    · have h2 : a.gcd b ≤ 2 := lucas_gcd_odd_even ht he
      have hpos : 0 < a.gcd b := Nat.gcd_pos_of_pos_left _ (lucasNat_pos t)
      by_cases hg1 : a.gcd b = 1
      · rw [hg1, one_mul] at hz
        have hz' := (lucas_square_iff (m+t)).mp ⟨z, by
          have hh := congrArg (fun v : ℕ => (v : ℤ)) hz
          simpa [b, Int.toNat_of_nonneg (lucas_pos (m+t)).le] using hh⟩
        have hmod := Nat.even_iff.mp he
        omega
      have hg2 : a.gcd b = 2 := by omega
      rw [hg2] at hy
      have hy' := (lucas_twice_square_iff t).mp ⟨y, by
        have hh := congrArg (fun v : ℕ => (v : ℤ)) hy
        simpa [a, Int.toNat_of_nonneg (lucas_pos t).le] using hh⟩
      have hmod := Nat.odd_iff.mp ht
      omega
    let d := t.gcd (m+t)
    have hg : a.gcd b = (L d).toNat := lucas_gcd_both_odd ht ho
    rw [hg] at hy hz
    obtain ⟨r, hr⟩ : d ∣ t := Nat.gcd_dvd_left _ _
    obtain ⟨s, hs⟩ : d ∣ m+t := Nat.gcd_dvd_right _ _
    have hodd1 := Nat.odd_mul.mp (hr ▸ ht)
    have hodd2 := Nat.odd_mul.mp (hs ▸ ho)
    have hy' : L (d*r) = L d * (y:ℤ)^2 := by
      rw [← hr]
      exact lucasNat_to_int_square hy
    have hz' : L (d*s) = L d * (z:ℤ)^2 := by
      rw [← hs]
      exact lucasNat_to_int_square hz
    rcases lucas_odd_square_ratio hodd1.1 hodd1.2 hy' with h1 | ⟨hd1,h3⟩ <;>
      rcases lucas_odd_square_ratio hodd2.1 hodd2.2 hz' with h2 | ⟨hd2,h4⟩
    · rw [h1, mul_one] at hr
      rw [h2, mul_one] at hs
      exact Or.inl (by omega)
    · rw [h1, mul_one, hd2] at hr
      rw [h4, hd2] at hs
      exact Or.inr ⟨by omega, hr⟩
    · rw [h3, hd1] at hr
      rw [h2, mul_one, hd1] at hs
      omega
    · rw [h3, hd1] at hr
      rw [h4, hd1] at hs
      exact Or.inl (by omega)
  · rintro (rfl | ⟨rfl,rfl⟩)
    · refine ⟨L t, ?_⟩
      rw [zero_add, lucas_double, ht.neg_one_pow]
      norm_num [L]
    · exact ⟨2, by decide⟩

private theorem lucas_fib_shift_six (n : ℕ) :
    L (n+6) = 9*L n+20*(Nat.fib n:ℤ) ∧
    (Nat.fib (n+6):ℤ) = 4*L n+9*(Nat.fib n:ℤ) := by
  induction n using Nat.twoStepInduction with
  | zero => decide
  | one => decide
  | more n h0 h1 =>
    have hL : L (n+2+6) = L (n+1+6)+L (n+6) := by
      rw [show n+2+6=n+6+2 by omega, L, show n+6+1=n+1+6 by omega]
    have hF : (Nat.fib (n+2+6):ℤ) = (Nat.fib (n+1+6):ℤ)+(Nat.fib (n+6):ℤ) := by
      rw [show n+2+6=n+6+2 by omega, Nat.fib_add_two, Nat.cast_add,
        show n+6+1=n+1+6 by omega, add_comm]
    constructor
    · rw [hL, h1.1, h0.1, L, Nat.fib_add_two, Nat.cast_add]
      ring
    · rw [hF, h1.2, h0.2, L, Nat.fib_add_two, Nat.cast_add]
      ring

/-- Positive norm-minus-one solutions arise from odd powers of 2 + √5. -/
theorem pell_five_negative (v : ℕ) (u : ℤ) (hu : 0 < u)
    (h : u^2 - 5*(v:ℤ)^2 = -1) :
    ∃ z : ℕ, Odd z ∧ 2*u = L (3*z) ∧ 2*(v:ℤ) = (Nat.fib (3*z):ℤ) := by
  induction v using Nat.strong_induction_on generalizing u with
  | h v ih =>
    by_cases h5 : 5 ≤ v
    · have h5i : (5:ℤ) ≤ (v:ℤ) := by exact_mod_cast h5
      have hv2 : (5:ℤ)^2 ≤ (v:ℤ)^2 := sq_le_sq' (by omega) h5i
      have hu2 : 2*(v:ℤ) < u := by
        by_contra! hle
        have hsq : u^2 ≤ (2*(v:ℤ))^2 := sq_le_sq' (by omega) hle
        nlinarith
      let k := 9*u-20*(v:ℤ)
      let w := 9*(v:ℤ)-4*u
      have hk : 0 < k := by
        dsimp [k]
        by_contra! hle
        have haux : 9*u ≤ 20*(v:ℤ) := by omega
        have hsq : (9*u)^2 ≤ (20*(v:ℤ))^2 := sq_le_sq' (by omega) haux
        nlinarith
      have hw : 0 < w := by
        dsimp [w]
        by_contra! hle
        have haux : 9*(v:ℤ) ≤ 4*u := by omega
        have hsq : (9*(v:ℤ))^2 ≤ (4*u)^2 := sq_le_sq' (by omega) haux
        nlinarith
      have hwv : w < (v:ℤ) := by dsimp [w]; omega
      have hwcast : (w.toNat:ℤ) = w := Int.toNat_of_nonneg hw.le
      have hwn : w.toNat < v := by
        exact_mod_cast (show (w.toNat:ℤ) < (v:ℤ) by rwa [hwcast])
      have hnorm : k^2 - 5*(w.toNat:ℤ)^2 = -1 := by
        rw [hwcast]
        dsimp [k,w]
        linear_combination h
      obtain ⟨z, hz, hkL, hwF⟩ := ih w.toNat hwn k hk hnorm
      rw [hwcast] at hwF
      have hshift := lucas_fib_shift_six (3*z)
      have hi : 3*(z+2) = 3*z+6 := by omega
      have hu' : 9*k+20*w=u := by dsimp [k,w]; ring
      have hv' : 4*k+9*w=(v:ℤ) := by dsimp [k,w]; ring
      refine ⟨z+2, hz.add_even (by decide), ?_, ?_⟩
      · rw [hi, hshift.1, ← hkL, ← hwF]
        linarith
      · rw [hi, hshift.2, ← hkL, ← hwF]
        linarith
    have hv4 : (v:ℤ) ≤ 4 := by exact_mod_cast (show v ≤ 4 by omega)
    have hU9 : u ≤ 9 := by
      by_contra! hh
      have hU : (10:ℤ)^2 ≤ u^2 := sq_le_sq' (by omega) (by omega)
      have hV : (v:ℤ)^2 ≤ (4:ℤ)^2 := sq_le_sq' (by omega) hv4
      nlinarith
    interval_cases v <;> interval_cases u <;> norm_num at h
    exact ⟨1,by decide,by decide,by decide⟩

private theorem fib_three_odd_shift {z : ℕ} (hodd : Odd z) (hz : 3 < z) :
    ∃ t : ℕ, L t % 4 = 3 ∧ (Nat.fib (3*z):ℤ) ≡ -2 [ZMOD L t] := by
  have ho := Nat.odd_iff.mp hodd
  by_cases h4 : z % 4 = 1
  · let s := (3*z-3)/4
    have hs : 3*z = 3+4*s := by dsimp [s]; omega
    obtain ⟨t,u,_,he,hm,hu,htu⟩ := lucas_shift_decomposition s (by omega)
    refine ⟨t,hm,?_⟩
    rw [hs,htu]
    simpa [Nat.fib] using fib_shift_even_odd 3 t u he hu
  let s := (3*z+3)/4
  have hs : 3*z+3 = 4*s := by dsimp [s]; omega
  obtain ⟨t,u,_,he,hm,hu,htu⟩ := lucas_shift_decomposition s (by omega)
  have hP : (Nat.fib (3*z+3):ℤ) ≡ 0 [ZMOD L t] := by
    rw [hs,htu,← zero_add (2*t*u)]
    simpa using fib_shift_even_odd 0 t u he hu
  have hP3 : (Nat.fib (3*z+6):ℤ) ≡ -2 [ZMOD L t] := by
    rw [show 3*z+6=3+(3*z+3) by omega,hs,htu]
    simpa [Nat.fib] using fib_shift_even_odd 3 t u he hu
  have h := fib_trace (3*z) 3
  norm_num at h
  have hh : (Nat.fib (3*z):ℤ) =
      (Nat.fib (3*z+6):ℤ)-L 3*(Nat.fib (3*z+3):ℤ) := by linarith
  refine ⟨t,hm,?_⟩
  rw [hh]
  simpa using hP3.sub (hP.mul_left (L 3))

private theorem lucas_gcd_four {t : ℕ} (hmod : L t % 4 = 3) :
    (4:ℤ).gcd ((L t).toNat:ℤ) = 1 := by
  change ((4:ℕ):ℤ).gcd ((L t).toNat:ℤ) = 1
  rw [Int.gcd_natCast_natCast, show (4:ℕ)=2^2 by decide]
  apply Nat.Coprime.gcd_eq_one
  apply Nat.Coprime.pow_left
  exact Nat.coprime_two_left.mpr
    (Nat.odd_iff.mpr (Nat.odd_of_mod_four_eq_three (lucas_nat_mod_four hmod)))

/-- The nontrivial factor in multiplication of the index by five cannot be a square. -/
theorem lucas_fifth_factor_not_square {k : ℕ} (hk : 1 < k) {x : ℕ}
    (h : L k^4 - 3*(-1:ℤ)^k*L k^2 + 1 = 5*(x:ℤ)^2) : False := by
  let e := (-1:ℤ)^k
  let P := L k
  let F := (Nat.fib k:ℤ)
  change P^4 - 3*e*P^2 + 1 = 5*(x:ℤ)^2 at h
  have hP : 3 ≤ P := lucas_ge_three hk
  have hF : 1 ≤ F := by
    change 1 ≤ (Nat.fib k : ℤ)
    exact_mod_cast (show 1 ≤ Nat.fib k from Nat.fib_pos.mpr (by omega))
  have he : e = 1 ∨ e = -1 := by
    rcases Nat.even_or_odd k with he | ho
    · exact Or.inl he.neg_one_pow
    · exact Or.inr ho.neg_one_pow
  have he2 : e^2 = 1 := by rcases he with h | h <;> rw [h] <;> decide
  have hX : 0 < (x:ℤ) := by
    by_contra! hx
    have h0 : (x:ℤ) = 0 := by omega
    rw [h0] at h
    have hb : (9:ℤ) ≤ P^2 := by
      have hh := sq_le_sq' (a:=3) (b:=P) (by omega) hP
      norm_num at hh
      exact hh
    rcases he with hh | hh <;> rw [hh] at h <;>
      nlinarith only [h,hb,sq_nonneg (P^2-6)]
  let v := (2*F^2+e).toNat
  have hv : (v:ℤ)=2*F^2+e := by
    apply Int.toNat_of_nonneg
    rcases he with h | h <;> rw [h] <;>
      nlinarith [sq_nonneg (F-1)]
  have hpell : P^2 - 5*F^2 = 4*e := fib_lucas_pell k
  have hPv : 5*(v:ℤ) = 2*P^2-3*e := by rw [hv]; linarith
  have hsquare : (2*P^2-3*e)^2 = 20*(x:ℤ)^2+5 := by
    linear_combination 4*h+9*he2
  have hnorm : (2*(x:ℤ))^2-5*(v:ℤ)^2 = -1 := by
    nlinarith [congrArg (fun z : ℤ => z^2) hPv, hsquare]
  obtain ⟨z,hz,_,hvz⟩ := pell_five_negative v (2*(x:ℤ)) (by omega) hnorm
  have hFz : 4*P^2 = 5*(Nat.fib (3*z):ℤ)+6*e := by linarith
  by_cases h3 : 3 < z
  · obtain ⟨t,hm,ht⟩ := fib_three_odd_shift hz h3
    have hs := (ht.mul_left 5).add (Int.ModEq.refl (n:=L t) (6*e))
    rw [← hFz, show 4*P^2=(2*P)^2 by ring] at hs
    have hcast : ((L t).toNat:ℤ)=L t := Int.toNat_of_nonneg (lucas_pos t).le
    rw [← hcast] at hs
    rcases he with h | h
    · rw [h] at hs
      exact neg_sq_not_sq (lucas_nat_mod_four hm) (gcd_lucas_two hm) (by norm_num at hs ⊢; exact hs)
    · rw [h] at hs
      exact neg_sq_not_sq (lucas_nat_mod_four hm) (lucas_gcd_four hm) (by norm_num at hs ⊢; exact hs)
  have ho := Nat.odd_iff.mp hz
  have hzc : z=1 ∨ z=3 := by omega
  rcases hzc with rfl | rfl
  · have hF3 : (Nat.fib (3*1):ℤ)=2 := by decide
    rw [hF3] at hFz
    rcases he with h | h <;> rw [h] at hFz <;> nlinarith [sq_nonneg (P-3)]
  · have hF9 : (Nat.fib (3*3):ℤ)=34 := by decide
    rw [hF9] at hFz
    by_cases h6 : P≤6
    · have hs : P^2 ≤ (6:ℤ)^2 := sq_le_sq' (by omega) h6
      rcases he with h | h <;> rw [h] at hFz <;> nlinarith
    · have hs : (7:ℤ)^2 ≤ P^2 := sq_le_sq' (by omega) (by omega)
      rcases he with h | h <;> rw [h] at hFz <;> nlinarith

private theorem fib_fifth_polynomial (n : ℕ) :
    (Nat.fib (5*n):ℤ) =
      (Nat.fib n:ℤ) * (L n^4 - 3*(-1:ℤ)^n*L n^2 + 1) := by
  let e := (-1:ℤ)^n
  let P := L n
  let F := (Nat.fib n:ℤ)
  have he : e^2 = 1 := by
    rcases Nat.even_or_odd n with h | h <;> dsimp [e] <;> rw [h.neg_one_pow] <;> decide
  have h2 : (Nat.fib (2*n):ℤ) = P*F := fib_lucas_double n
  have h3 : (Nat.fib (3*n):ℤ) = (P^2-e)*F := by
    have h := fib_trace n n
    rw [show n+2*n=3*n by ring, show n+n=2*n by ring, h2] at h
    change (Nat.fib (3*n):ℤ)+e*F = P*(P*F) at h
    linear_combination h
  have h4 : (Nat.fib (4*n):ℤ) = P*(P^2-2*e)*F := by
    have h := fib_trace (2*n) n
    rw [show 2*n+2*n=4*n by ring, show 2*n+n=3*n by ring,h2,h3] at h
    change (Nat.fib (4*n):ℤ)+e*(P*F) = P*((P^2-e)*F) at h
    linear_combination h
  have h5 := fib_trace (3*n) n
  rw [show 3*n+2*n=5*n by ring, show 3*n+n=4*n by ring,h3,h4] at h5
  change (Nat.fib (5*n):ℤ)+e*((P^2-e)*F) = P*(P*(P^2-2*e)*F) at h5
  change (Nat.fib (5*n):ℤ) = F*(P^4-3*e*P^2+1)
  linear_combination h5 + F*he

private theorem fib_fifth_factor (n : ℕ) :
    ∃ G : ℕ, Nat.fib (5*n) = 5*(Nat.fib n*G) ∧ G%5=1 ∧
      (G:ℤ) ≡ 1 [ZMOD (Nat.fib n:ℤ)] ∧
      L n^4 - 3*(-1:ℤ)^n*L n^2 + 1 = 5*(G:ℤ) := by
  let e := (-1:ℤ)^n
  let P := L n
  let F := (Nat.fib n:ℤ)
  let A := 5*F^4+5*e*F^2+1
  have he : e=1 ∨ e= -1 := by
    rcases Nat.even_or_odd n with h | h
    · exact Or.inl h.neg_one_pow
    · exact Or.inr h.neg_one_pow
  have he2 : e^2=1 := by rcases he with h | h <;> rw [h] <;> decide
  have hA : 0 ≤ A := by
    by_cases hn : n=0
    · subst n
      decide
    have hF : 1 ≤ F := by
      change 1 ≤ (Nat.fib n:ℤ)
      exact_mod_cast (show 1≤Nat.fib n from Nat.fib_pos.mpr (by omega))
    have hF2 : 1 ≤ F^2 := by nlinarith [sq_nonneg (F-1)]
    have hb : 0 ≤ F^2+e := by rcases he with h | h <;> omega
    have hfactor : A=5*F^2*(F^2+e)+1 := by dsimp [A]; ring
    rw [hfactor]
    positivity
  let G := A.toNat
  have hG : (G:ℤ)=A := Int.toNat_of_nonneg hA
  have hpell : P^2-5*F^2=4*e := fib_lucas_pell n
  have hP : P^4 - 3*e*P^2 + 1 = 5*(G:ℤ) := by
    rw [hG]
    change P^4 - 3*e*P^2 + 1 = 5*(5*F^4+5*e*F^2+1)
    linear_combination (P^2+5*F^2+e)*hpell + 4*he2
  refine ⟨G, ?_, ?_, ?_, hP⟩
  · have h := fib_fifth_polynomial n
    change (Nat.fib (5*n):ℤ) = F*(P^4-3*e*P^2+1) at h
    rw [hP] at h
    exact_mod_cast (show (Nat.fib (5*n):ℤ)=5*((Nat.fib n:ℤ)*(G:ℤ)) by
      change (Nat.fib (5*n):ℤ)=5*(F*(G:ℤ))
      linear_combination h)
  · have hs : (G:ℤ) % 5 = 1 := by
      rw [hG]
      have hfactor : A=5*(F^4+e*F^2)+1 := by dsimp [A]; ring
      rw [hfactor]
      omega
    exact_mod_cast (show ((G%5 : ℕ) : ℤ)=1 by rw [Int.natCast_mod]; exact hs)
  · change (G:ℤ) ≡ 1 [ZMOD F]
    apply Int.modEq_iff_dvd.mpr
    refine ⟨-(5*F^3+5*e*F), ?_⟩
    rw [hG]
    dsimp [A]
    ring

private theorem five_dvd_fib_iff (n : ℕ) : 5 ∣ Nat.fib n ↔ 5 ∣ n := by
  constructor
  · intro hn
    let d := (5:ℕ).gcd n
    have hd : Nat.fib d = 5 := by
      change Nat.fib ((5:ℕ).gcd n) = 5
      rw [Nat.fib_gcd, show Nat.fib 5=5 by decide, Nat.gcd_eq_left_iff_dvd.mpr hn]
    have hdl : d ≤ 5 := Nat.gcd_le_left n (by decide)
    have he : d=5 := by
      interval_cases d <;> norm_num [Nat.fib] at hd
      rfl
    rw [← he]
    exact Nat.gcd_dvd_right _ _
  · intro hn
    have h := Nat.fib_dvd _ _ hn
    rwa [show Nat.fib 5=5 by decide] at h

private theorem fib_v5 (n : ℕ) (hn : 0<n) : (Nat.fib n).factorization 5 = n.factorization 5 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hp : 5 ∣ n
    · obtain ⟨k,hk⟩ := hp
      have hk0 : 0<k := by omega
      have hkn : k<n := by omega
      have hfk : Nat.fib k ≠ 0 := (Nat.fib_pos.mpr hk0).ne'
      obtain ⟨G,hG,hG5,_,_⟩ := fib_fifth_factor k
      have hG0 : G ≠ 0 := by omega
      have hGv : G.factorization 5=0 := by
        apply Nat.factorization_eq_zero_of_not_dvd
        rw [Nat.dvd_iff_mod_eq_zero]
        omega
      have hp0 : (5:ℕ) ≠ 0 := by decide
      rw [hk,hG,Nat.factorization_mul hp0 (Nat.mul_ne_zero hfk hG0),
        Nat.factorization_mul hfk hG0,Nat.factorization_mul hp0 hk0.ne',
        Finsupp.add_apply,Finsupp.add_apply,Finsupp.add_apply,hGv,add_zero,ih k hkn hk0]
    · rw [Nat.factorization_eq_zero_of_not_dvd hp,
        Nat.factorization_eq_zero_of_not_dvd (mt (five_dvd_fib_iff n).mp hp)]

private theorem fib_factor_coprime {k G : ℕ} (hm : (G:ℤ) ≡ 1 [ZMOD (Nat.fib k:ℤ)]) :
    (Nat.fib k).Coprime G := by
  change (Nat.fib k).gcd G=1
  let d := (Nat.fib k).gcd G
  have hdF : (d:ℤ) ∣ (Nat.fib k:ℤ) :=
    Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left _ _)
  have hdG : (d:ℤ) ∣ (G:ℤ) :=
    Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right _ _)
  have h0 := (hdF.trans hm.dvd).add hdG
  have h1 : (d:ℤ) ∣ (1:ℤ) := by simpa using h0
  exact Nat.dvd_one.mp (Int.natCast_dvd_natCast.mp (show (d:ℤ) ∣ ((1:ℕ):ℤ) from h1))

/-- The factor five in a square Fibonacci quotient forces the indices 1 and 5. -/
theorem fib_weighted_five_ratio {n d x : ℕ} (hn : 0<n) (hd : 0<d) (hdn : d∣n)
    (hx : Nat.fib n = 5 * (Nat.fib d*x^2)) : n=5 ∧ d=1 := by
  obtain ⟨r, hr⟩ := hdn
  have hr0 : r≠0 := by intro h; rw [h,mul_zero] at hr; omega
  have hfd : Nat.fib d ≠ 0 := (Nat.fib_pos.mpr hd).ne'
  have hx0 : x≠0 := by
    intro h
    rw [h] at hx
    have hfn := Nat.fib_pos.mpr hn
    norm_num at hx
    omega
  have h5r : 5∣r := by
    by_contra hf
    have hrv : r.factorization 5=0 := Nat.factorization_eq_zero_of_not_dvd hf
    have hp0 : (5:ℕ) ≠ 0 := by decide
    have hv := fib_v5 n hn
    rw [hx,Nat.factorization_mul hp0 (Nat.mul_ne_zero hfd (pow_ne_zero _ hx0)),
      Nat.factorization_mul hfd (pow_ne_zero _ hx0),
      Nat.factorization_pow,Finsupp.add_apply,Finsupp.add_apply,Finsupp.smul_apply,
      fib_v5 d hd] at hv
    have hnv : n.factorization 5=d.factorization 5 := by
      rw [hr,Nat.factorization_mul hd.ne' hr0,Finsupp.add_apply,hrv,add_zero]
    rw [hnv,Nat.prime_five.factorization_self] at hv
    omega
  obtain ⟨s, hs⟩ := h5r
  let k := d*s
  have hnK : n=5*k := by rw [hr,hs]; dsimp [k]; ring
  have hk : 0<k := by omega
  obtain ⟨G,hG,_,hGmod,hGP⟩ := fib_fifth_factor k
  obtain ⟨q,hq⟩ := Nat.fib_dvd d k (show d∣k from ⟨s,rfl⟩)
  have hProd : Nat.fib d * (q*G) = Nat.fib d * x^2 := by
    have h := hx
    rw [hnK,hG,hq] at h
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0<5)
    simpa only [mul_assoc] using h
  have hProd' : q*G=x^2 := Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hfd) hProd
  have hcp : q.Coprime G :=
    (fib_factor_coprime hGmod).coprime_dvd_left ⟨Nat.fib d,by simpa only [mul_comm] using hq⟩
  have hunit : IsUnit (gcd G q) := by
    change IsUnit (G.gcd q)
    rw [hcp.symm.gcd_eq_one]
    exact isUnit_one
  have hProd'' : G*q=x^2 := by rwa [mul_comm]
  obtain ⟨y,hy⟩ := exists_eq_pow_of_mul_eq_pow hunit hProd''
  have hy' : (G:ℤ)=(y:ℤ)^2 := by exact_mod_cast hy
  rw [hy'] at hGP
  have hk1 : k=1 := by
    by_contra hb
    exact lucas_fifth_factor_not_square (by omega) hGP
  have hdd : d∣k := ⟨s,rfl⟩
  exact ⟨by omega,Nat.dvd_one.mp (hk1 ▸ hdd)⟩

private theorem fib_five_product_even {t r : ℕ} (ht : Even t) (ht0 : 0<t)
    (htr : t≤r) {x : ℕ} (hx : 5 * (Nat.fib t*Nat.fib r) = x^2) :
    t=2 ∧ r=5 := by
  let d := t.gcd r
  have hd : 0<d := Nat.gcd_pos_of_pos_left _ ht0
  have hr0 : 0<r := ht0.trans_le htr
  have htd : d∣t := Nat.gcd_dvd_left _ _
  have hrd : d∣r := Nat.gcd_dvd_right _ _
  rcases prime_weighted_square_split Nat.prime_five (Nat.fib_pos.mpr ht0) hx with
    ⟨y,z,hy,hz⟩ | ⟨y,z,hy,hz⟩
  · rw [← Nat.fib_gcd] at hy
    change Nat.fib t = Nat.fib d*(5*y^2) at hy
    have he : Nat.fib t = 5*(Nat.fib d*y^2) := hy.trans (by ring)
    have h5 := (fib_weighted_five_ratio ht0 hd htd he).1
    have hmod := Nat.even_iff.mp ht
    omega
  rw [← Nat.fib_gcd] at hy hz
  change Nat.fib t = Nat.fib d*y^2 at hy
  change Nat.fib r = Nat.fib d*(5*z^2) at hz
  have he : Nat.fib r = 5*(Nat.fib d*z^2) := hz.trans (by ring)
  obtain ⟨hr5,hd1⟩ := fib_weighted_five_ratio hr0 hd hrd he
  rw [hd1,Nat.fib_one,one_mul] at hy
  have hclass := (fib_square_iff t).mp ⟨y,hy⟩
  have hmod := Nat.even_iff.mp ht
  exact ⟨by omega,hr5⟩

/-- All square Lucas differences with a nonzero even half-gap. -/
theorem lucas_difference_even_half_gap_square_iff (m t : ℕ)
    (ht : Even t) (ht0 : 0<t) :
    (∃ x : ℤ, L (m+2*t)-L m=x^2) ↔ m=3 ∧ t=2 := by
  constructor
  · rintro ⟨x,hx⟩
    rw [lucas_difference_even_half_gap m t ht] at hx
    have hNat : 5*(Nat.fib t*Nat.fib (m+t))=x.natAbs^2 := by
      exact_mod_cast (show 5*((Nat.fib t:ℤ)*(Nat.fib (m+t):ℤ))=(x.natAbs:ℤ)^2 by
        rw [Int.natCast_natAbs,sq_abs,← mul_assoc]
        exact hx)
    obtain ⟨ht2,hr5⟩ := fib_five_product_even ht ht0 (by omega) hNat
    exact ⟨by omega,ht2⟩
  · rintro ⟨rfl,rfl⟩
    exact ⟨5,by decide⟩

/-- Şiar–Keskin's same-parity classification for nonnegative roots and distinct indices. -/
theorem lucas_difference_same_parity {i j m : ℕ} (hji : j < i) (hpar : i % 2 = j % 2)
    (hm : (m:ℤ)^2=L i-L j) :
    (i=4 ∧ j=2 ∧ m=2) ∨ (i=7 ∧ j=3 ∧ m=5) ∨
      ∃ t : ℕ, Odd t ∧ i=2*t ∧ j=0 ∧ (m:ℤ)=L t := by
  let t := (i-j)/2
  have hi : i=j+2*t := by dsimp [t]; omega
  have ht0 : 0<t := by omega
  have he : L (j+2*t)-L j=(m:ℤ)^2 := hi ▸ hm.symm
  rcases Nat.even_or_odd t with ht | ht
  · obtain ⟨hj,ht2⟩ := (lucas_difference_even_half_gap_square_iff j t ht ht0).mp ⟨_,he⟩
    have hi7 : i=7 := by omega
    rw [hi7,hj,show L 7-L 3=(5:ℤ)^2 by decide] at hm
    have h := (sq_eq_sq₀ (by positivity) (by decide : (0:ℤ)≤5)).mp hm
    exact Or.inr (Or.inl ⟨hi7,hj,by exact_mod_cast h⟩)
  rcases (lucas_difference_odd_half_gap_square_iff j t ht).mp ⟨_,he⟩ with hj | ⟨hj,ht1⟩
  · have hi2 : i=2*t := by omega
    rw [hi2,hj,lucas_double,ht.neg_one_pow] at hm
    have hsq : (m:ℤ)^2=L t^2 := by norm_num [L] at hm ⊢; exact hm
    exact Or.inr (Or.inr ⟨t,ht,hi2,hj,(sq_eq_sq₀ (by positivity) (lucas_pos t).le).mp hsq⟩)
  · have hi4 : i=4 := by omega
    rw [hi4,hj,show L 4-L 2=(2:ℤ)^2 by decide] at hm
    have h := (sq_eq_sq₀ (by positivity) (by decide : (0:ℤ)≤2)).mp hm
    exact Or.inl ⟨hi4,hj,by exact_mod_cast h⟩

/-- The gap-one square differences have upper index 3 or 5. -/
theorem lucas_difference_gap_one {j m : ℕ} (hm : (m:ℤ)^2=L (j+1)-L j) :
    (j=2 ∧ m=1) ∨ (j=4 ∧ m=2) := by
  rcases j with _ | j
  · norm_num [L] at hm
    nlinarith
  have h : (m:ℤ)^2=L j := by
    change (m:ℤ)^2=L (j+2)-L (j+1) at hm
    rw [L,add_sub_cancel_left] at hm
    exact hm
  rcases (lucas_square_iff j).mp ⟨_,h.symm⟩ with rfl | rfl
  · left
    refine ⟨rfl,?_⟩
    have h1 : (m:ℤ)^2=(1:ℤ)^2 := h.trans (by decide)
    exact_mod_cast (sq_eq_sq₀ (by positivity) (by decide : (0:ℤ)≤1)).mp h1
  · right
    refine ⟨rfl,?_⟩
    have h2 : (m:ℤ)^2=(2:ℤ)^2 := h.trans (by decide)
    exact_mod_cast (sq_eq_sq₀ (by positivity) (by decide : (0:ℤ)≤2)).mp h2

/-- The gap-three square difference is L 8 - L 5. -/
theorem lucas_difference_gap_three {j m : ℕ} (hm : (m:ℤ)^2=L (j+3)-L j) :
    j=5 ∧ m=6 := by
  have h : (m:ℤ)^2=2*L (j+1) := by
    rw [show j+3=(j+1)+2 by omega,L,L] at hm
    linarith
  have hd : (2:ℕ) ∣ m := by
    apply Nat.prime_two.dvd_of_dvd_pow
    have hz : (2:ℤ) ∣ (m:ℤ)^2 := ⟨L (j+1),h⟩
    exact_mod_cast hz
  obtain ⟨k,hk⟩ := hd
  rw [hk,Nat.cast_mul] at h
  have hkL : L (j+1)=2*(k:ℤ)^2 := by push_cast at h; nlinarith
  have hj := (lucas_twice_square_iff (j+1)).mp ⟨k,hkL⟩
  have hje : j=5 := by omega
  rw [hje,show L (5+1)=(18:ℤ) by decide] at hkL
  have hsq : (k:ℤ)^2=(3:ℤ)^2 := by linarith
  have hk3 : k=3 := by
    exact_mod_cast (sq_eq_sq₀ (by positivity) (by decide : (0:ℤ)≤3)).mp hsq
  exact ⟨hje,by omega⟩

end OMA.A221471

namespace LucasDifferences
open OMA.S_oeis_a221471
open scoped goldenRatio

theorem closed (n : ℕ) : (L n : ℝ) = φ^n + ψ^n :=
  OMA.A221471.lucas_binet n

theorem product_identity (r d : ℕ) :
    L (r+2*d) = L (r+d)*L d - (-1:ℤ)^d*L r := by
  have h := OMA.A221471.lucas_trace r d
  linear_combination h

theorem twice (k : ℕ) : L (2*k) = L k ^ 2 - 2 * (-1:ℤ)^k :=
  OMA.A221471.lucas_double k

theorem positive (n : ℕ) : 0 < L n :=
  OMA.A221471.lucas_pos n

theorem increasing : StrictMono (fun n => L (n+1)) := by
  apply strictMono_nat_of_lt_succ
  intro n
  change L (n+1) < L (n+2)
  rw [L]; have := positive n; omega

theorem monotone {i j : ℕ} (hi : 1 ≤ i) (hij : i≤j) : L i ≤ L j := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i≠0)
  obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j≠0)
  exact increasing.monotone (by omega : a≤b)

theorem twice_le (r : ℕ) (hr : 2≤r) : 2*L r ≤ L (r+2) := by
  have h := monotone (i:=r) (j:=r+1) (by omega) (by omega)
  rw [L]; omega

theorem three_halves (r : ℕ) (hr : 3≤r) : 3*L r ≤ 2*L (r+1) := by
  obtain ⟨t,rfl⟩ : ∃ t, r=t+2 := ⟨r-2,by omega⟩
  have h := monotone (i:=t) (j:=t+1) (by omega) (by omega)
  change 3*L (t+2) ≤ 2*L ((t+1)+2)
  change 3*(L (t+1)+L t) ≤ 2*((L (t+1)+L t)+L (t+1))
  omega

theorem sign_cases (k : ℕ) : (-1:ℤ)^k=1 ∨ (-1:ℤ)^k= -1 := by
  rcases Nat.even_or_odd k with h|h
  · exact Or.inl h.neg_one_pow
  · exact Or.inr h.neg_one_pow

end LucasDifferences

namespace LucasDifferences
open OMA.S_oeis_a221471

theorem square_gap {x b : ℤ} (hx : 0≤x) (hb : 1≤b)
    (lo : -(2*b-1)<x^2-b^2) (hi : x^2-b^2<2*b-1) : x=b := by
  rcases lt_trichotomy x b with h|h|h
  · have g : x^2 ≤ (b-1)^2 := sq_le_sq' (by omega) (by omega)
    nlinarith
  · exact h
  · have g : (b+1)^2 ≤ x^2 := sq_le_sq' (by omega) (by omega)
    nlinarith

theorem small_index {k j m : ℕ} (hk : 6≤k) (hj : j≤k)
    (hs : (m:ℤ)^2=L (2*k)-L j) : (m:ℤ)=L k ∧ j=0 := by
  have base := monotone (i:=6) (j:=k) (by decide) hk
  have minA : 18≤L k := by simpa only [show L 6=18 by decide] using base
  have hjk : L j ≤ L k := by
    by_cases h : j=0
    · subst j; change 2≤L k; omega
    · exact monotone (by omega) hj
  have p := positive j
  rw [twice] at hs
  have near : (m:ℤ)=L k := by
    apply square_gap (by positivity) (by omega)
    all_goals rcases sign_cases k with h|h <;> rw [h] at hs <;> linarith
  refine ⟨near,?_⟩
  rw [near] at hs
  have val : L j=2 := by rcases sign_cases k with h|h <;> rw [h] at hs <;> linarith
  by_contra h
  have hj2 : 2≤j := by
    by_contra! hj1
    have hjone : j=1 := by omega
    subst j; contradiction
  have lim := monotone (i:=2) (j:=j) (by decide) hj2
  change 3≤L j at lim
  omega

/-- The error in the Lucas product identity is too large for equality and
too small to reach either adjacent square. All comparisons are integral. -/
theorem no_offset_square {a d e m s t : ℤ} (hm : 0 ≤ m) (hd : 0<d)
    (large : d^2+2*d+10 ≤ e) (ratio : 3*e≤2*a)
    (signS : s=1 ∨ s= -1) (signT : t=1 ∨ t= -1)
    (eq : m^2=a^2-2*t-(a*d-s*e)) : False := by
  have disc : (2*m)^2-(2*a-d)^2=4*s*e-8*t-d^2 := by nlinarith
  have bound : 2*m=2*a-d := by
    apply square_gap (by omega) (by nlinarith [sq_nonneg d])
    all_goals rcases signS with rfl|rfl <;> rcases signT with rfl|rfl <;> nlinarith [sq_nonneg d]
  rw [bound,sub_self] at disc
  rcases signS with rfl|rfl <;> rcases signT with rfl|rfl <;> nlinarith [sq_nonneg d]

theorem middle_index {k d m : ℕ} (hd : 1≤d) (hk : 3*d+6≤k) :
    (m:ℤ)^2 ≠ L (2*k)-L (k+d) := by
  let r := k-d
  have rk : r+d=k := by dsimp [r]; omega
  have rbig : 2*d+6≤r := by dsimp [r]; omega
  have ld := positive d
  have le1 := monotone hd (j:=2*d) (by omega)
  have ld2 := twice d
  have p2 : 3 ≤ L (2*d) := by
    have h := monotone (i:=2) (j:=2*d) (by decide) (by omega)
    exact h
  have g1 := twice_le (2*d) (by omega)
  have g2 := twice_le (2*d+2) (by omega)
  have g3 := twice_le (2*d+4) (by omega)
  have g4 := monotone (i:=2*d+6) (j:=r) (by omega) rbig
  have large : L d^2+2*L d+10 ≤ L r := by
    rcases sign_cases d with h|h <;> rw [h] at ld2 <;> linarith
  have ratio := three_halves r (by omega)
  have le2 := monotone (i:=r+1) (j:=k) (by omega) (by omega)
  have add := product_identity r d
  rw [show r+2*d=k+d by omega,rk] at add
  intro eq
  rw [twice,add] at eq
  exact no_offset_square (by positivity) ld large (by omega) (sign_cases d) (sign_cases k) eq

end LucasDifferences

namespace LucasDifferences
open OMA.S_oeis_a221471

theorem odd_witness (t : ℕ) : L (2*t+1)^2=L (2*(2*t+1))-L 0 := by
  have odd : Odd (2*t+1) := ⟨t,by omega⟩
  rw [twice,odd.neg_one_pow]
  change _ = _ - 2
  ring

theorem in_sector {i j m k : ℕ} (hi : i=2*k) (hk : 6≤k)
    (bound : 3*j+6 ≤ 4*k) (eq : (m:ℤ)^2=L i-L j) :
    ∃ t : ℕ, (m:ℤ)=L (2*t+1) := by
  subst i
  by_cases hj : j≤k
  · obtain ⟨hm,rfl⟩ := small_index hk hj eq
    rcases Nat.even_or_odd k with even|⟨t,ht⟩
    · rw [hm,twice,even.neg_one_pow] at eq
      change _ = _ - 2 at eq
      linarith
    · exact ⟨t,by rwa [← ht]⟩
  · let d := j-k
    have hd : 1≤d := by dsimp [d]; omega
    have kd : 3*d+6≤k := by dsimp [d]; omega
    have off : j=k+d := by dsimp [d]; omega
    exact False.elim (middle_index hd kd (off ▸ eq))

theorem expected_witness {m : ℕ}
    (h : m ∈ ([0,2,3,5,6,14,57] : List ℕ) ∨ ∃ t : ℕ, (m:ℤ)=L (2*t+1)) :
    ∃ i j : ℕ, (m:ℤ)^2=L i-L j := by
  rcases h with mem|⟨t,h⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact ⟨0,0,by decide⟩
    · exact ⟨4,2,by decide⟩
    · exact ⟨5,0,by decide⟩
    · exact ⟨7,3,by decide⟩
    · exact ⟨8,5,by decide⟩
    · exact ⟨11,2,by decide⟩
    · exact ⟨17,12,by decide⟩
  · exact ⟨2*(2*t+1),0,by rw [h,odd_witness]⟩

theorem enumerate (upper : ∀ m : ℕ, (∃ i j : ℕ, (m:ℤ)^2=L i-L j) →
    m ∈ ([0,2,3,5,6,14,57] : List ℕ) ∨ ∃ t : ℕ, (m:ℤ)=L (2*t+1)) :
    ∀ n, a (n+1) = if n<12 then [0,1,2,3,4,5,6,11,14,29,57,76].getD n 0
      else (L (2*(n-12)+11)).toNat := by
  let f (n : ℕ) : ℕ := if n<12 then [0,1,2,3,4,5,6,11,14,29,57,76].getD n 0
    else (L (2*(n-12)+11)).toNat
  have tail (n : ℕ) (h : 12≤n) : (f n:ℤ)=L (2*(n-12)+11) := by
    simp [f,show ¬n<12 by omega,Int.toNat_of_nonneg (positive _).le]
  have mono : StrictMono f := by
    apply strictMono_nat_of_lt_succ
    intro n
    by_cases hn : n<12
    · interval_cases n <;> decide
    · have h := increasing (a:=2*(n-12)+10) (b:=2*(n+1-12)+10) (by omega)
      change L (2*(n-12)+11)<L (2*(n+1-12)+11) at h
      rw [← tail n (by omega),← tail (n+1) (by omega)] at h
      exact_mod_cast h
  let p (m : ℕ) := ∃ i j : ℕ, (m:ℤ)^2=L i-L j
  have onto (m : ℕ) (mem : p m) : ∃ n, f n=m := by
    rcases upper m mem with mem|⟨t,h⟩
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl
      exacts [⟨0,rfl⟩,⟨2,rfl⟩,⟨3,rfl⟩,⟨5,rfl⟩,⟨6,rfl⟩,⟨8,rfl⟩,⟨10,rfl⟩]
    · by_cases ht : t<5
      · interval_cases t <;> norm_num [L] at h
        exacts [⟨1,by change 1=m; omega⟩,⟨4,by change 4=m; omega⟩,⟨7,by change 11=m; omega⟩,⟨9,by change 29=m; omega⟩,⟨11,by change 76=m; omega⟩]
      · refine ⟨t+7,?_⟩
        have id := tail (t+7) (by omega)
        rw [show 2*(t+7-12)+11=2*t+1 by omega,←h] at id
        exact_mod_cast id
  have into (n : ℕ) : p (f n) := by
    by_cases hn : n<12
    · interval_cases n
      exacts [⟨0,0,by decide⟩,⟨0,1,by decide⟩,⟨4,2,by decide⟩,⟨5,0,by decide⟩,
        ⟨6,0,by decide⟩,⟨7,3,by decide⟩,⟨8,5,by decide⟩,⟨10,0,by decide⟩,
        ⟨11,2,by decide⟩,⟨14,0,by decide⟩,⟨17,12,by decide⟩,⟨18,0,by decide⟩]
    · apply expected_witness
      exact Or.inr ⟨n-12+5,by rw [tail n (by omega),show 2*(n-12+5)+1=2*(n-12)+11 by omega]⟩
  have inf : (Set.ofPred p).Infinite := by
    apply (Set.infinite_range_of_injective mono.injective).mono
    rintro m ⟨n,rfl⟩
    exact into n
  intro n
  change Nat.nth p n=f n
  symm
  apply Nat.eq_nth_of_strictMonoOn_of_mapsTo_of_surjOn (p:=p) f _ (fun _ _ => into _) (mono.strictMonoOn _) (fun hf => (inf hf).elim)
  intro m hm
  obtain ⟨n,hn⟩ := onto m hm
  exact ⟨n,fun hf => (inf hf).elim,hn⟩

end LucasDifferences

namespace LucasDifferences
open OMA.S_oeis_a221471

theorem step_four (j : ℕ) : L (j+4)=3*L (j+2)-L j := by
  change (L (j+2)+L (j+1))+L (j+2) = 3*L (j+2)-L j
  change ((L (j+1)+L j)+L (j+1))+(L (j+1)+L j) = 3*(L (j+1)+L j)-L j
  ring

open PowerSeries in
theorem from_enumeration (value : ∀ n : ℕ, a (n+1) = if n<12 then
    [0,1,2,3,4,5,6,11,14,29,57,76].getD n 0 else (L (2*(n-12)+11)).toNat) :
    type_of% @OMA.S_oeis_a221471.main := by
  have tail (t : ℕ) : (a (t+13):ℤ)=L (2*t+11) := by
    rw [show t+13=(t+12)+1 by omega,value,if_neg (by omega),
      show t+12-12=t by omega,Int.toNat_of_nonneg (positive _).le]
  have av (n : ℕ) (h : 1≤n) : a n = if n-1<12 then
      [0,1,2,3,4,5,6,11,14,29,57,76].getD (n-1) 0 else (L (2*(n-1-12)+11)).toNat := by
    simpa only [Nat.sub_add_cancel h] using value (n-1)
  have recur (n : ℕ) (hn : 13<n) : (a n:ℤ)=3*a (n-1)-a (n-2) := by
    by_cases h : n=14
    · subst n
      norm_num [av 14 (by decide),av 13 (by decide),av 12 (by decide),L]
    · obtain ⟨t,rfl⟩ : ∃ t,n=t+15 := ⟨n-15,by omega⟩
      rw [show t+15=(t+2)+13 by omega,show t+2+13-1=(t+1)+13 by omega,
        show t+2+13-2=t+13 by omega,tail,tail,tail]
      rw [show 2*(t+2)+11=(2*t+11)+4 by omega,show 2*(t+1)+11=(2*t+11)+2 by omega]
      exact step_four _
  refine ⟨recur,?_,?_⟩
  · intro n hn
    obtain ⟨t,rfl⟩ : ∃ t,n=t+13 := ⟨n-13,by omega⟩
    rw [tail,show 2*(t+13-8)+1=2*t+11 by omega]
  · let F : PowerSeries ℚ := PowerSeries.mk fun n => if n=0 then 0 else (a n:ℚ)
    change F*(X^2-3*X+1) = _
    rw [show F*(X^2-3*X+1)=F*X^2-C (3:ℚ)*(F*X)+F by simp only [map_ofNat]; ring]
    rw [show X ^ 2 * (28 * X ^ 11 - 66 * X ^ 10 - 16 * X ^ 9 - 2 * X ^ 8 - 13 * X ^ 7 - 2 * X ^ 6 -
        5 * X ^ 5 - 4 * X ^ 4 - 3 * X ^ 3 - 2 * X ^ 2 - X + 1) =
        (C (28:ℚ) * X^13) + (C (-66:ℚ) * X^12) + (C (-16:ℚ) * X^11) + (C (-2:ℚ) * X^10) + (C (-13:ℚ) * X^9) + (C (-2:ℚ) * X^8) + (C (-5:ℚ) * X^7) + (C (-4:ℚ) * X^6) + (C (-3:ℚ) * X^5) + (C (-2:ℚ) * X^4) + (C (-1:ℚ) * X^3) + (C (1:ℚ) * X^2) by simp only [map_ofNat,map_neg,map_one]; ring]
    ext n
    have one := coeff_mul_X_pow' F 1 n
    simp only [pow_one] at one
    simp only [map_add,map_sub,coeff_C_mul_X_pow]
    simp only [coeff_C_mul,coeff_mul_X_pow',one,
      F,coeff_mk]
    by_cases hn : n≤13
    · interval_cases n <;> norm_num [av, L,Int.toNat]
    · have eq := recur n (by omega)
      simp only [if_pos (show 2≤n by omega),if_pos (show 1≤n by omega),
        if_neg (show n-2≠0 by omega),if_neg (show n-1≠0 by omega),if_neg (show n≠0 by omega)]
      simp only [if_neg (show n≠2 by omega), if_neg (show n≠3 by omega), if_neg (show n≠4 by omega), if_neg (show n≠5 by omega), if_neg (show n≠6 by omega), if_neg (show n≠7 by omega), if_neg (show n≠8 by omega), if_neg (show n≠9 by omega), if_neg (show n≠10 by omega), if_neg (show n≠11 by omega), if_neg (show n≠12 by omega), if_neg (show n≠13 by omega),add_zero]
      exact_mod_cast (show (a (n-2):ℤ)-3*a (n-1)+a n=0 by linarith)

end LucasDifferences

namespace LucasDifferences
open OMA.S_oeis_a221471

theorem small_initial {i j m : ℕ} (hi : i<18) (eq : (m:ℤ)^2=L i-L j) :
    m ∈ ([0,2,3,5,6,14,57] : List ℕ) ∨ ∃ t : ℕ, (m:ℤ)=L (2*t+1) := by
  have bound : L i≤L 17 := by
    by_cases z : i=0
    · subst i; decide
    · exact monotone (by omega) (by omega)
  have hj : j<18 := by
    by_contra! h
    have gt := increasing (a:=16) (b:=j-1) (by omega)
    change L 17 < L (j-1+1) at gt
    rw [show j-1+1=j by omega] at gt
    nlinarith [sq_nonneg (m:ℤ)]
  have hm60 : m<60 := by
    change L i≤3571 at bound
    have pos:=positive j
    by_contra! h
    have ge : (60:ℤ) ≤ m := by exact_mod_cast h
    nlinarith [sq_le_sq' (show -(m:ℤ)≤60 by omega) ge]
  let tbl : List ℤ := [2,1,3,4,7,11,18,29,47,76,123,199,322,521,843,1364,2207,3571]
  have vals : ∀ n : Fin 18, L n.val=tbl.getD n.val 0 := by decide
  have table : ∀ k l : Fin 18, ∀ u : Fin 60, (u.val:ℤ)^2=tbl.getD k.val 0-tbl.getD l.val 0 →
      u.val ∈ ([0,1,2,3,4,5,6,11,14,29,57] : List ℕ) := by decide
  rw [vals ⟨i,hi⟩,vals ⟨j,hj⟩] at eq
  have hm := table ⟨i,hi⟩ ⟨j,hj⟩ ⟨m,hm60⟩ eq
  change m ∈ ([0,1,2,3,4,5,6,11,14,29,57] : List ℕ) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals first | exact Or.inl (by decide) | exact Or.inr ⟨0,by decide⟩ |
    exact Or.inr ⟨1,by decide⟩ | exact Or.inr ⟨2,by decide⟩ | exact Or.inr ⟨3,by decide⟩

end LucasDifferences

namespace OMA.R_oeis_a221471_R2
open OMA.S_oeis_a221471 LucasDifferences

/-- Odd upper index, even lower index, and a gap of at least five. -/
def H1 : Prop := ∀ k j m : ℕ, 9≤k → j%2=0 → j+5≤2*k+1 →
    (m:ℤ)^2=L (2*k+1)-L j →
    m ∈ ([0,2,3,5,6,14,57] : List ℕ) ∨ ∃ t : ℕ, (m:ℤ)=L (2*t+1)

/-- Even upper index and odd lower index in the upper portion of the even-index region. -/
def H2 : Prop := ∀ k j m : ℕ, 9≤k → j%2=1 → j+5≤2*k → 4*k<3*j+6 →
    (m:ℤ)^2=L (2*k)-L j →
    m ∈ ([0,2,3,5,6,14,57] : List ℕ) ∨ ∃ t : ℕ, (m:ℤ)=L (2*t+1)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a221471.main := by
  intro odd even
  apply from_enumeration
  apply enumerate
  rintro m ⟨i,j,eq⟩
  by_cases hi : i<18
  · exact small_initial hi eq
  by_cases m0 : m=0
  · subst m
    exact Or.inl (by simp)
  have hji : j < i := by
    by_contra! h
    have hl := monotone (show 1 ≤ i by omega) h
    have hn : (0:ℤ)<(m:ℤ) := by exact_mod_cast (Nat.pos_of_ne_zero m0)
    have hsq : 0<(m:ℤ)^2 := pow_pos hn 2
    linarith
  by_cases par : i % 2 = j % 2
  · rcases A221471.lucas_difference_same_parity hji par eq with h | h | ⟨t,ht,_,_,hm⟩
    · exact Or.inl (by simp [h.2.2])
    · exact Or.inl (by simp [h.2.2])
    · obtain ⟨u,hu⟩ := ht
      exact Or.inr ⟨u,by simpa only [hu] using hm⟩
  by_cases hg1 : i=j+1
  · rcases A221471.lucas_difference_gap_one (hg1 ▸ eq) with h | h
    · exact Or.inr ⟨0,by rw [h.2]; decide⟩
    · exact Or.inl (by simp [h.2])
  by_cases hg3 : i=j+3
  · have h := A221471.lucas_difference_gap_three (hg3 ▸ eq)
    exact Or.inl (by simp [h.2])
  have gap : j + 5 ≤ i := by omega
  rcases Nat.even_or_odd i with ⟨k,hk⟩ | ⟨k,hk⟩
  · have id : i=2*k := by omega
    by_cases far : 4*k<3*j+6
    · exact even k j m (by omega) (by omega) (by omega) far (id ▸ eq)
    · exact Or.inr (in_sector id (by omega) (by omega) eq)
  · exact odd k j m (by omega) (by omega) (by omega) (hk ▸ eq)

end OMA.R_oeis_a221471_R2
