import OMAStatements.S_oeis_a336981
import Mathlib

-- Reduction oeis-a336981.R1 of A336981 (Z.-W. Sun, Conjecture IX1(i)).
-- Credit: @MK-Henry
-- Write a(n) = S(n) / D(n) with S(n) = sum_(k<n) (4290k+367) 3136^(n-1-k) C(2k,k) T_k(14,1) T_k(17,16)
-- and D(n) = n C(2n-1,n-1). Proved here, with s(n) the binary digit sum:
--   v2(D(n)) = s(n-1) (Legendre and Kummer for p = 2);
--   T_k(14,1) = sum_i C(k,i) 12^(k-i) C(2i,i), from x^2 + 14x + 1 = (x+1)^2 + 12x, hence 2^s(k) | T_k(14,1);
--   2^s(k) | C(2k,k) and 2^6 | 3136, so every summand of S(n) is divisible by 2^(6(n-1-k) + 2 s(k)),
--   which is at least 2^(s(n-1)+1) for n >= 2 (s is subadditive and s(n-1) >= 1).
-- Hence 2 never divides the denominator of a(n), and as soon as a(n) is an integer it is even for n >= 2.
-- What remains is integrality at the odd primes, split by the CM field Q(sqrt(-15)) of the underlying
-- Ramanujan-type series sum_k t(k) = 5390/pi:
--   H1: odd primes p with (-15/p) = -1 (this includes p = 7, where the divisibility even holds term by
--       term, checked for n <= 6000);
--   H2: the other odd primes, (-15/p) = 1, and p = 3, 5.
-- Checked exactly: a(n) is an integer for n <= 12000 and even for 1 < n <= 12000. For p/2 < n <= p the
-- odd-prime part is the single congruence sum_(k <= (p-1)/2) (4290k+367) u_k 3136^(-k) = 0 mod p
-- (u_k = C(2k,k) T_k(14,1) T_k(17,16)), true for p < 140; see the notes on the problem page.

namespace OMA.R_oeis_a336981_R1

open OMA.S_oeis_a336981 Polynomial

def H1 : Prop :=
  ∀ n p : ℕ, 1 ≤ n → p.Prime → p ≠ 2 → jacobiSym (-15) p = -1 → ¬ p ∣ (a n).den

def H2 : Prop :=
  ∀ n p : ℕ, 1 ≤ n → p.Prime → p ≠ 2 → jacobiSym (-15) p ≠ -1 → ¬ p ∣ (a n).den

-- s n = (Nat.digits 2 n).sum is the binary digit sum.

lemma fact2 (n : ℕ) : padicValNat 2 n.factorial = n - (Nat.digits 2 n).sum := by
  have h := @sub_one_mul_padicValNat_factorial 2 ⟨Nat.prime_two⟩ n
  simpa using h

lemma s_le (n : ℕ) : (Nat.digits 2 n).sum ≤ n := Nat.digit_sum_le 2 n

lemma s_double (k : ℕ) : (Nat.digits 2 (2 * k)).sum = (Nat.digits 2 k).sum := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · rw [Nat.digits_def' (by norm_num) (by omega)]
    simp [Nat.mul_mod_right, Nat.mul_div_cancel_left k (by norm_num : 0 < 2)]

lemma s_double_add_one (k : ℕ) :
    (Nat.digits 2 (2 * k + 1)).sum = (Nat.digits 2 k).sum + 1 := by
  rw [Nat.digits_def' (by norm_num) (by omega)]
  have h1 : (2 * k + 1) % 2 = 1 := by omega
  have h2 : (2 * k + 1) / 2 = k := by omega
  rw [h1, h2, List.sum_cons]
  ring

/-- Kummer for p = 2: v2(C(a+b, a)) + s(a+b) = s(a) + s(b). -/
lemma v2_choose (a b : ℕ) :
    padicValNat 2 ((a + b).choose a) + (Nat.digits 2 (a + b)).sum =
      (Nat.digits 2 a).sum + (Nat.digits 2 b).sum := by
  have hfac := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right a b)
  rw [Nat.add_sub_cancel_left] at hfac
  have hc : (a + b).choose a ≠ 0 := (Nat.choose_pos (Nat.le_add_right a b)).ne'
  have hv : padicValNat 2 ((a + b).choose a * a.factorial * b.factorial) = padicValNat 2 (a + b).factorial := by rw [hfac]
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [padicValNat.mul (by positivity) (Nat.factorial_ne_zero b),
    padicValNat.mul hc (Nat.factorial_ne_zero a), fact2, fact2, fact2] at hv
  have := s_le a
  have := s_le b
  have := s_le (a + b)
  omega

lemma s_add_le (a b : ℕ) :
    (Nat.digits 2 (a + b)).sum ≤ (Nat.digits 2 a).sum + (Nat.digits 2 b).sum := by
  have := v2_choose a b
  omega

lemma v2_central (k : ℕ) : padicValNat 2 ((2 * k).choose k) = (Nat.digits 2 k).sum := by
  have h := v2_choose k k
  rw [show k + k = 2 * k by ring, s_double] at h
  omega

lemma s_pos : ∀ n : ℕ, 1 ≤ n → 1 ≤ (Nat.digits 2 n).sum := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    rcases Nat.even_or_odd n with ⟨q, hq⟩ | ⟨q, hq⟩
    · rw [show n = 2 * q by omega, s_double]
      exact ih q (by omega) (by omega)
    · rw [hq, s_double_add_one]
      omega

/-- v2 of the denominator n C(2n-1, n-1) is s(n-1). -/
lemma v2_den (n : ℕ) (hn : 1 ≤ n) :
    padicValNat 2 (n * (2 * n - 1).choose (n - 1)) = (Nat.digits 2 (n - 1)).sum := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hc : (2 * n - 1).choose (n - 1) ≠ 0 := (Nat.choose_pos (by omega)).ne'
  rw [padicValNat.mul (by omega) hc]
  -- v2(C(2n-1, n-1)) from Kummer with a = n-1, b = n
  have h1 := v2_choose (n - 1) n
  rw [show n - 1 + n = 2 * (n - 1) + 1 by omega, s_double_add_one] at h1
  rw [show 2 * n - 1 = 2 * (n - 1) + 1 by omega]
  -- v2(n) from n! = n (n-1)!
  have h2 : padicValNat 2 n.factorial = padicValNat 2 n + padicValNat 2 (n - 1).factorial := by
    rw [show n = (n - 1) + 1 by omega, Nat.factorial_succ, padicValNat.mul (by omega)
      (Nat.factorial_ne_zero _)]
    simp
  rw [fact2, fact2] at h2
  have := s_le n
  have := s_le (n - 1)
  have := s_pos n hn
  omega

/-- T_k(14,1) = sum_i C(k,i) 12^(k-i) C(2i,i), from x^2 + 14x + 1 = (x+1)^2 + 12x. -/
lemma T14_formula (k : ℕ) :
    T k 14 1 = ∑ i ∈ Finset.range (k + 1), (k.choose i : ℤ) * 12 ^ (k - i) * ((2 * i).choose i : ℤ) := by
  unfold T
  have e : (X ^ 2 + C (14 : ℤ) * X + C 1 : ℤ[X]) = (X + 1) ^ 2 + C 12 * X := by
    rw [show (C (14 : ℤ) : ℤ[X]) = C 2 + C 12 by rw [← C_add]; norm_num]
    simp only [map_ofNat, C_1]
    ring
  rw [e, add_pow, finsetSum_coeff]
  apply Finset.sum_congr rfl
  intro i hi
  have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [show ((X + 1) ^ 2) ^ i * (C (12 : ℤ) * X) ^ (k - i) * ((k.choose i : ℕ) : ℤ[X]) =
      C ((k.choose i : ℤ) * 12 ^ (k - i)) * (X + 1) ^ (2 * i) * X ^ (k - i) by
    rw [← C_eq_natCast, mul_pow, ← pow_mul, ← C_pow, C_mul]; ring]
  rw [coeff_mul_X_pow', if_pos (Nat.sub_le k i), coeff_C_mul, coeff_X_add_one_pow,
    show k - (k - i) = i by omega]

lemma pow_s_dvd_choose (k i : ℕ) (hik : i ≤ k) :
    (2 : ℤ) ^ ((Nat.digits 2 i).sum + (Nat.digits 2 (k - i)).sum - (Nat.digits 2 k).sum) ∣
      (k.choose i : ℤ) := by
  have h := v2_choose i (k - i)
  rw [show i + (k - i) = k by omega] at h
  have hd : 2 ^ padicValNat 2 (k.choose i) ∣ k.choose i := pow_padicValNat_dvd
  rw [show (Nat.digits 2 i).sum + (Nat.digits 2 (k - i)).sum - (Nat.digits 2 k).sum =
    padicValNat 2 (k.choose i) by omega]
  exact_mod_cast hd

lemma pow_s_dvd_central (k : ℕ) : (2 : ℤ) ^ (Nat.digits 2 k).sum ∣ ((2 * k).choose k : ℤ) := by
  have hd : 2 ^ padicValNat 2 ((2 * k).choose k) ∣ (2 * k).choose k := pow_padicValNat_dvd
  rw [v2_central] at hd
  exact_mod_cast hd

/-- 2^s(k) divides T_k(14,1). -/
lemma pow_s_dvd_T14 (k : ℕ) : (2 : ℤ) ^ (Nat.digits 2 k).sum ∣ T k 14 1 := by
  rw [T14_formula]
  apply Finset.dvd_sum
  intro i hi
  have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have h1 := pow_s_dvd_choose k i hik
  have h2 : (2 : ℤ) ^ (2 * (k - i)) ∣ 12 ^ (k - i) := by
    rw [pow_mul]; exact pow_dvd_pow_of_dvd (by norm_num) _
  have h3 := pow_s_dvd_central i
  have hsum := v2_choose i (k - i)
  rw [show i + (k - i) = k by omega] at hsum
  have hsl := s_le (k - i)
  have hex : (Nat.digits 2 k).sum ≤
      ((Nat.digits 2 i).sum + (Nat.digits 2 (k - i)).sum - (Nat.digits 2 k).sum) +
        2 * (k - i) + (Nat.digits 2 i).sum := by omega
  calc (2 : ℤ) ^ (Nat.digits 2 k).sum
      ∣ 2 ^ (((Nat.digits 2 i).sum + (Nat.digits 2 (k - i)).sum - (Nat.digits 2 k).sum) +
        2 * (k - i) + (Nat.digits 2 i).sum) := pow_dvd_pow 2 hex
    _ = 2 ^ ((Nat.digits 2 i).sum + (Nat.digits 2 (k - i)).sum - (Nat.digits 2 k).sum) *
        2 ^ (2 * (k - i)) * 2 ^ (Nat.digits 2 i).sum := by rw [pow_add, pow_add]
    _ ∣ (k.choose i : ℤ) * 12 ^ (k - i) * ((2 * i).choose i : ℤ) :=
        mul_dvd_mul (mul_dvd_mul h1 h2) h3

/-- Every summand of S(n) is divisible by 2^(s(n-1)+1) when n ≥ 2. -/
lemma term_dvd (n k : ℕ) (hn : 2 ≤ n) (hk : k < n) :
    (2 : ℤ) ^ ((Nat.digits 2 (n - 1)).sum + 1) ∣
      ((4290 * k + 367) * 3136 ^ (n - 1 - k) * ((2 * k).choose k : ℤ) * T k 14 1 *
        T k 17 16 : ℤ) := by
  have h1 : (2 : ℤ) ^ (6 * (n - 1 - k)) ∣ 3136 ^ (n - 1 - k) := by
    rw [pow_mul]; exact pow_dvd_pow_of_dvd (by norm_num) _
  have h2 := pow_s_dvd_central k
  have h3 := pow_s_dvd_T14 k
  have hex : (Nat.digits 2 (n - 1)).sum + 1 ≤
      6 * (n - 1 - k) + (Nat.digits 2 k).sum + (Nat.digits 2 k).sum := by
    rcases Nat.lt_or_ge k (n - 1) with hlt | hge
    · have hs := s_add_le k (n - 1 - k)
      rw [show k + (n - 1 - k) = n - 1 by omega] at hs
      have := s_le (n - 1 - k)
      omega
    · have hk1 : k = n - 1 := by omega
      subst hk1
      have := s_pos (n - 1) (by omega)
      omega
  calc (2 : ℤ) ^ ((Nat.digits 2 (n - 1)).sum + 1)
      ∣ 2 ^ (6 * (n - 1 - k) + (Nat.digits 2 k).sum + (Nat.digits 2 k).sum) := pow_dvd_pow 2 hex
    _ = 2 ^ (6 * (n - 1 - k)) * 2 ^ (Nat.digits 2 k).sum * 2 ^ (Nat.digits 2 k).sum := by
        rw [pow_add, pow_add]
    _ ∣ 3136 ^ (n - 1 - k) * ((2 * k).choose k : ℤ) * T k 14 1 :=
        mul_dvd_mul (mul_dvd_mul h1 h2) h3
    _ ∣ ((4290 * k + 367) * 3136 ^ (n - 1 - k) * ((2 * k).choose k : ℤ) * T k 14 1 *
        T k 17 16 : ℤ) := by
        apply Dvd.intro ((4290 * k + 367) * T k 17 16)
        ring

/-- If p^(v_p D) divides S, then p does not divide the denominator of S / D. -/
lemma den_not_dvd {p : ℕ} (hp : p.Prime) {S : ℤ} {D : ℕ} (hD : 0 < D)
    (h : (p : ℤ) ^ padicValNat p D ∣ S) : ¬ p ∣ ((S : ℚ) / (D : ℚ)).den := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨D', hD'⟩ : p ^ padicValNat p D ∣ D := pow_padicValNat_dvd
  have key : ¬ p ^ (padicValNat p D + 1) ∣ D := pow_succ_padicValNat_not_dvd hD.ne'
  generalize padicValNat p D = e at hD' key h
  obtain ⟨S', hS'⟩ := h
  have hnd : ¬ p ∣ D' := by
    intro hd
    apply key
    rw [hD', pow_succ]
    exact mul_dvd_mul_left _ hd
  have hpe : (p : ℚ) ^ e ≠ 0 := pow_ne_zero _ (by exact_mod_cast hp.ne_zero)
  have hq : (S : ℚ) / (D : ℚ) = (S' : ℚ) / (D' : ℚ) := by
    rw [hS', hD']
    push_cast
    rw [mul_div_mul_left _ _ hpe]
  rw [hq]
  intro hdvd
  have h1 : (((S' : ℚ) / (D' : ℚ)).den : ℤ) ∣ (D' : ℤ) := by
    have := Rat.den_dvd S' D'
    rwa [Rat.divInt_eq_div] at this
  have h2 : (p : ℤ) ∣ (D' : ℤ) := dvd_trans (by exact_mod_cast hdvd) h1
  exact hnd (by exact_mod_cast h2)

theorem main_of
    (H : ∀ n p : ℕ, 1 ≤ n → p.Prime → p ≠ 2 → ¬ p ∣ (a n).den) :
    type_of% @OMA.S_oeis_a336981.main := by
  have ha : ∀ n, a n = ((∑ k ∈ Finset.range n, ((4290 * k + 367) * 3136 ^ (n - 1 - k) *
      ((2 * k).choose k : ℤ) * T k 14 1 * T k 17 16 : ℤ) : ℤ) : ℚ) /
        ((n * (2 * n - 1).choose (n - 1) : ℕ) : ℚ) := by
    intro n
    simp only [a, Nat.cast_mul]
  have hS : ∀ n, 1 ≤ n → (2 : ℤ) ^ padicValNat 2 (n * (2 * n - 1).choose (n - 1)) ∣
      (∑ k ∈ Finset.range n, ((4290 * k + 367) * 3136 ^ (n - 1 - k) *
        ((2 * k).choose k : ℤ) * T k 14 1 * T k 17 16 : ℤ)) := by
    intro n hn
    rw [v2_den n hn]
    rcases (show n = 1 ∨ 2 ≤ n by omega) with rfl | hn2
    · simp
    · apply Finset.dvd_sum
      intro k hk
      exact dvd_trans (pow_dvd_pow 2 (Nat.le_succ _))
        (term_dvd n k hn2 (Finset.mem_range.mp hk))
  have hDpos : ∀ n, 1 ≤ n → 0 < n * (2 * n - 1).choose (n - 1) := fun n hn =>
    Nat.mul_pos (by omega) (Nat.choose_pos (by omega))
  have h2 : ∀ n, 1 ≤ n → ¬ 2 ∣ (a n).den := by
    intro n hn
    rw [ha]
    exact den_not_dvd Nat.prime_two (hDpos n hn) (by exact_mod_cast hS n hn)
  have hint : ∀ n, 1 ≤ n → (a n).den = 1 := by
    intro n hn
    by_contra hne
    have hp := Nat.minFac_prime hne
    have hd := Nat.minFac_dvd (a n).den
    by_cases h2' : (a n).den.minFac = 2
    · exact h2 n hn (h2' ▸ hd)
    · exact H n _ hn hp h2' hd
  refine ⟨fun n hn => ⟨(a n).num, (Rat.coe_int_num_of_den_eq_one (hint n hn)).symm⟩, ?_⟩
  intro n hn
  have hz : ((a n).num : ℚ) = a n := Rat.coe_int_num_of_den_eq_one (hint n (by omega))
  refine ⟨(a n).num, hz.symm, ?_⟩
  -- z * D = S
  have hD := hDpos n (by omega)
  have hzS : (a n).num * ((n * (2 * n - 1).choose (n - 1) : ℕ) : ℤ) =
      (∑ k ∈ Finset.range n, ((4290 * k + 367) * 3136 ^ (n - 1 - k) *
        ((2 * k).choose k : ℤ) * T k 14 1 * T k 17 16 : ℤ)) := by
    have h := hz.trans (ha n)
    have hD' : ((n * (2 * n - 1).choose (n - 1) : ℕ) : ℚ) ≠ 0 := by exact_mod_cast hD.ne'
    rw [eq_div_iff hD'] at h
    exact_mod_cast h
  -- 2^(s(n-1)+1) divides S, and D = 2^s(n-1) * D' with D' odd
  have hS2 : (2 : ℤ) ^ ((Nat.digits 2 (n - 1)).sum + 1) ∣
      (∑ k ∈ Finset.range n, ((4290 * k + 367) * 3136 ^ (n - 1 - k) *
        ((2 * k).choose k : ℤ) * T k 14 1 * T k 17 16 : ℤ)) := by
    apply Finset.dvd_sum
    intro k hk
    exact term_dvd n k (by omega) (Finset.mem_range.mp hk)
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have key : ¬ 2 ^ ((Nat.digits 2 (n - 1)).sum + 1) ∣ n * (2 * n - 1).choose (n - 1) := by
    rw [← v2_den n (by omega)]
    exact pow_succ_padicValNat_not_dvd hD.ne'
  obtain ⟨D', hD'⟩ : 2 ^ (Nat.digits 2 (n - 1)).sum ∣ n * (2 * n - 1).choose (n - 1) := by
    rw [← v2_den n (by omega)]
    exact pow_padicValNat_dvd
  have hnd : ¬ 2 ∣ D' := by
    intro hd
    apply key
    rw [hD', pow_succ]
    exact mul_dvd_mul_left _ hd
  rw [← hzS, hD'] at hS2
  push_cast at hS2
  have hS3 : (2 : ℤ) ^ (Nat.digits 2 (n - 1)).sum * 2 ∣
      (2 : ℤ) ^ (Nat.digits 2 (n - 1)).sum * ((a n).num * D') := by
    rw [← pow_succ]
    have e : (a n).num * (2 ^ (Nat.digits 2 (n - 1)).sum * (D' : ℤ)) =
        2 ^ (Nat.digits 2 (n - 1)).sum * ((a n).num * D') := by ring
    rw [← e]
    exact hS2
  rw [mul_dvd_mul_iff_left (pow_ne_zero _ (by norm_num))] at hS3
  rcases Int.prime_two.dvd_or_dvd hS3 with h | h
  · exact even_iff_two_dvd.mpr h
  · exact absurd (by exact_mod_cast h) hnd

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a336981.main := by
  intro h1 h2
  apply main_of
  intro n p hn hp hp2
  by_cases hj : jacobiSym (-15) p = -1
  · exact h1 n p hn hp hp2 hj
  · exact h2 n p hn hp hp2 hj

end OMA.R_oeis_a336981_R1
