import OMAReductions.R_mo_461219_R1_H1_R1
import Mathlib

namespace OMA.P_mo_461219_R1_H1_R1_H1

open Finset Nat

private lemma sigma_prime_pow_mul_sub (q a : ℕ) (hq : q.Prime) :
    (q - 1) * (∑ d ∈ (q ^ a).divisors, d) = q ^ (a + 1) - 1 := by
  rw [Nat.divisors_prime_pow hq, sum_map]
  simp only [Function.Embedding.coeFn_mk]
  have hq1 : 1 ≤ q := hq.one_le
  have h1 : (q - 1) * (∑ i ∈ range (a + 1), q ^ i) + 1 = q ^ (a + 1) := by
    induction a with
    | zero => simp; omega
    | succ a ih =>
      rw [sum_range_succ, mul_add]
      have hpow : (q - 1) * q ^ (a + 1) + q ^ (a + 1) = q ^ (a + 1 + 1) := by
        zify [hq1]; ring
      omega
  omega

private lemma exists_prime_pow_dvd_sigma {N p : ℕ} (hN : N ≠ 0) (hp : p.Prime)
    (hdvd : p ∣ ∑ d ∈ N.divisors, d) :
    ∃ q ∈ N.primeFactors, p ∣ ∑ d ∈ (q ^ (N.factorization q)).divisors, d := by
  have hsig : ∑ d ∈ N.divisors, d = ArithmeticFunction.sigma 1 N := by
    simp [ArithmeticFunction.sigma_apply]
  rw [hsig] at hdvd
  have hprod : ArithmeticFunction.sigma 1 N =
      ∏ q ∈ N.primeFactors, ArithmeticFunction.sigma 1 (q ^ (N.factorization q)) := by
    conv_lhs => rw [← Nat.factorization_prod_pow_eq_self hN]
    rw [Finsupp.prod, Nat.support_factorization]
    exact ArithmeticFunction.isMultiplicative_sigma.map_prod (fun q => q ^ N.factorization q)
      N.primeFactors (fun a ha b hb hab =>
      Nat.Coprime.pow _ _ ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors ha)
        (Nat.prime_of_mem_primeFactors hb)).mpr hab))
  rw [hprod] at hdvd
  obtain ⟨q, hq_mem, hq_dvd⟩ := hp.prime.dvd_finsetProd_iff _ |>.mp hdvd
  exact ⟨q, hq_mem, by simpa [ArithmeticFunction.sigma_apply] using hq_dvd⟩

private lemma main_proof : OMA.R_mo_461219_R1_H1_R1.H1 := by
  intro p N k hp hpk hN_eq hdvd hN0
  have hk1 : 1 ≤ k := by
    by_contra hk0
    have hk : k = 0 := by omega
    subst hk
    rcases hN_eq with h1 | h1
    · omega
    · have hN1 : N = 1 := by omega
      subst hN1
      simp only [Nat.divisors_one, sum_singleton] at hdvd
      have := Nat.le_of_dvd (by norm_num) hdvd
      have := hp.two_le
      omega
  have hp12 : 12 ≤ p := by omega
  have h2kp : 2 * k * p = 2 * (k * p) := by ring
  have hN_odd : N % 2 = 1 := by rcases hN_eq with h | h <;> omega
  have hN_le : N ≤ 2 * k * p + 1 := by rcases hN_eq with h | h <;> omega
  obtain ⟨q, hq_mem, hq_dvd⟩ := exists_prime_pow_dvd_sigma hN0 hp hdvd
  have hq : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
  have hq_dvd_N : q ∣ N := Nat.dvd_of_mem_primeFactors hq_mem
  have hq3 : 3 ≤ q := by
    have hq2 : 2 ≤ q := hq.two_le
    by_contra hlt
    have hqeq : q = 2 := by omega
    subst hqeq
    omega
  set a := N.factorization q
  have ha1 : 1 ≤ a := by
    have := Nat.Prime.factorization_pos_of_dvd hq hN0 hq_dvd_N
    omega
  have hqa_dvd : q ^ a ∣ N := Nat.ordProj_dvd N q
  set r := N / q ^ a
  have hr_mul : r * q ^ a = N := Nat.div_mul_cancel hqa_dvd
  have hr_pos : 1 ≤ r := Nat.pos_of_ne_zero (fun h0 => by rw [h0, zero_mul] at hr_mul; exact hN0 hr_mul.symm)
  have hq_not_dvd_r : ¬ q ∣ r := by
    intro hqr
    have hpow : q ^ (a + 1) ∣ N := by
      rcases hqr with ⟨t, ht⟩
      refine ⟨t, ?_⟩
      calc N = r * q ^ a := hr_mul.symm
        _ = (q * t) * q ^ a := by rw [ht]
        _ = q ^ (a + 1) * t := by rw [_root_.pow_succ']; ring
    have hle := (hq.pow_dvd_iff_le_factorization hN0).mp hpow
    omega
  -- p | q^(a+1) - 1, so q^(a+1) ≡ 1 [MOD p]
  have hqa1_mod : q ^ (a + 1) ≡ 1 [MOD p] := by
    have hsub := sigma_prime_pow_mul_sub q a hq
    have hpdvd : p ∣ q ^ (a + 1) - 1 := by
      rw [← hsub]
      exact dvd_mul_of_dvd_right hq_dvd (q - 1)
    have hge1 : 1 ≤ q ^ (a + 1) := Nat.one_le_pow _ _ hq.pos
    exact ((Nat.modEq_iff_dvd' hge1).mpr hpdvd).symm
  -- Multiply r * q^a = N by q: r * q^(a+1) = N * q
  have hrq_mod : r ≡ r * q ^ (a + 1) [MOD p] := by
    simpa using (hqa1_mod.mul_left r).symm
  have hrq_eq : r * q ^ (a + 1) = N * q := by
    rw [pow_succ, ← mul_assoc, hr_mul]
  -- Case split: a = 1 vs a >= 2
  by_cases ha : a = 1
  · -- a = 1: p | q + 1
    have hsig1 : ∑ d ∈ (q ^ 1).divisors, d = q + 1 := by
      rw [pow_one, hq.divisors, sum_pair hq.ne_one.symm]; ring
    rw [ha, hsig1] at hq_dvd
    have hq_ge : p - 1 ≤ q := by
      have := Nat.le_of_dvd (by omega) hq_dvd
      omega
    have hr_lt : r < 3 * k := by
      by_contra hge
      have h1 : 3 * k * (p - 1) ≤ r * q :=
        Nat.mul_le_mul (by omega) hq_ge
      rw [ha, pow_one] at hr_mul
      have h2 : 3 * k * (p - 1) + 3 * k = 3 * k * p := by
        have hp1 : 1 ≤ p := by omega
        zify [hp1]; ring
      nlinarith
    have hr_lt_p : r + 1 < p := by omega
    have hq_mod : q + 1 ≡ 0 [MOD p] := Nat.modEq_zero_iff_dvd.mpr hq_dvd
    rcases hN_eq with hN_minus | hN_plus
    · -- N + 1 = 2 * k * p
      have h1 : r + q ≡ 0 [MOD p] := by
        have hNq : N * q + q = 2 * k * p * q := by
          have : (N + 1) * q = 2 * k * p * q := by rw [hN_minus]
          linarith
        have h2 : r + q ≡ N * q + q [MOD p] := by
          rw [← hrq_eq]; exact hrq_mod.add_right q
        have h3 : N * q + q ≡ 0 [MOD p] := by
          rw [hNq]; exact Nat.modEq_zero_iff_dvd.mpr ⟨2 * k * q, by ring⟩
        exact h2.trans h3
      have hr1_mod : r ≡ 1 [MOD p] := by
        have h2 : r + q ≡ 1 + q [MOD p] := by
          simpa [add_comm q 1] using h1.trans hq_mod.symm
        exact Nat.ModEq.add_right_cancel' q h2
      have hr1 : r = 1 := by
        have hrm : r % p = 1 % p := hr1_mod
        rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hrm
        exact hrm
      have hNq : N = q := by rw [← hr_mul, hr1, ha, pow_one, one_mul]
      exact ⟨hNq ▸ hq, hN_minus⟩
    · -- N = 2 * k * p + 1: contradiction!
      exfalso
      have h1 : r ≡ q [MOD p] := by
        have hNq : N * q = 2 * k * p * q + q := by rw [hN_plus]; ring
        have h2 : r ≡ N * q [MOD p] := by rw [← hrq_eq]; exact hrq_mod
        have h3 : N * q ≡ q [MOD p] := by
          rw [hNq]
          have : 2 * k * p * q ≡ 0 [MOD p] := Nat.modEq_zero_iff_dvd.mpr ⟨2 * k * q, by ring⟩
          simpa using this.add_right q
        exact h2.trans h3
      have hrp : p ∣ r + 1 := Nat.modEq_zero_iff_dvd.mp ((h1.add_right 1).trans hq_mod)
      have := Nat.le_of_dvd (by omega) hrp
      omega
  · -- a >= 2: both 2 * q < p and 2 * r < p, contradiction!
    exfalso
    have ha2 : 2 ≤ a := by omega
    have hq2_le : q ^ 2 ≤ N := by
      calc q ^ 2 ≤ q ^ a := Nat.pow_le_pow_right hq.pos ha2
        _ ≤ r * q ^ a := Nat.le_mul_of_pos_left _ hr_pos
        _ = N := hr_mul
    have h2q_lt_p : 2 * q < p := by
      have hsq : (2 * q) ^ 2 < p ^ 2 := by
        calc (2 * q) ^ 2 = 4 * q ^ 2 := by ring
          _ ≤ 4 * N := Nat.mul_le_mul_left 4 hq2_le
          _ ≤ 4 * (2 * k * p + 1) := Nat.mul_le_mul_left 4 hN_le
          _ < p ^ 2 := by nlinarith
      nlinarith
    have hsig_pos : 0 < ∑ d ∈ (q ^ a).divisors, d := by
      have h1 : 1 ∈ (q ^ a).divisors := Nat.one_mem_divisors.mpr (pow_ne_zero a hq.ne_zero)
      exact (single_le_sum (fun _ _ => Nat.zero_le _) h1).trans_lt' (by norm_num)
    have hp_le_sig : p ≤ ∑ d ∈ (q ^ a).divisors, d := Nat.le_of_dvd hsig_pos hq_dvd
    have h2sig_lt : 2 * (∑ d ∈ (q ^ a).divisors, d) < 3 * q ^ a := by
      have hsub := sigma_prime_pow_mul_sub q a hq
      have h1 : (q - 1) * (∑ d ∈ (q ^ a).divisors, d) < q * q ^ a := by
        rw [hsub, _root_.pow_succ']
        have : 0 < q * q ^ a := mul_pos hq.pos (pow_pos hq.pos a)
        omega
      have h2 : 2 * q ≤ 3 * (q - 1) := by omega
      have h3 : (q - 1) * (2 * (∑ d ∈ (q ^ a).divisors, d)) < (q - 1) * (3 * q ^ a) := by
        calc (q - 1) * (2 * (∑ d ∈ (q ^ a).divisors, d))
            = 2 * ((q - 1) * (∑ d ∈ (q ^ a).divisors, d)) := by ring
          _ < 2 * (q * q ^ a) := Nat.mul_lt_mul_of_pos_left h1 (by norm_num)
          _ = (2 * q) * q ^ a := by ring
          _ ≤ (3 * (q - 1)) * q ^ a := Nat.mul_le_mul_right _ h2
          _ = (q - 1) * (3 * q ^ a) := by ring
      exact Nat.lt_of_mul_lt_mul_left h3
    have h2p_lt : 2 * p < 3 * q ^ a := by omega
    have h2r_lt_p : 2 * r < p := by
      have h1 : 2 * r * p < 3 * N := by
        calc 2 * r * p = r * (2 * p) := by ring
          _ < r * (3 * q ^ a) := Nat.mul_lt_mul_of_pos_left h2p_lt hr_pos
          _ = 3 * (r * q ^ a) := by ring
          _ = 3 * N := by rw [hr_mul]
      have h2 : 2 * r * p < 6 * k * p + 3 := by nlinarith
      have h3 : 2 * r ≤ 6 * k := by nlinarith
      omega
    rcases hN_eq with hN_minus | hN_plus
    · have h1 : p ∣ r + q := by
        have hNq : N * q + q = 2 * k * p * q := by
          have : (N + 1) * q = 2 * k * p * q := by rw [hN_minus]
          linarith
        have h2 : r + q ≡ N * q + q [MOD p] := by
          rw [← hrq_eq]; exact hrq_mod.add_right q
        have h3 : N * q + q ≡ 0 [MOD p] := by
          rw [hNq]; exact Nat.modEq_zero_iff_dvd.mpr ⟨2 * k * q, by ring⟩
        exact Nat.modEq_zero_iff_dvd.mp (h2.trans h3)
      have := Nat.le_of_dvd (by omega) h1
      omega
    · have h1 : r ≡ q [MOD p] := by
        have hNq : N * q = 2 * k * p * q + q := by rw [hN_plus]; ring
        have h2 : r ≡ N * q [MOD p] := by rw [← hrq_eq]; exact hrq_mod
        have h3 : N * q ≡ q [MOD p] := by
          rw [hNq]
          have : 2 * k * p * q ≡ 0 [MOD p] := Nat.modEq_zero_iff_dvd.mpr ⟨2 * k * q, by ring⟩
          simpa using this.add_right q
        exact h2.trans h3
      have hreq : r = q := by
        have hrm : r % p = q % p := h1
        rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hrm
        exact hrm
      exact hq_not_dvd_r (hreq ▸ dvd_rfl)

end OMA.P_mo_461219_R1_H1_R1_H1

theorem OMA.solution : OMA.R_mo_461219_R1_H1_R1.H1 :=
  OMA.P_mo_461219_R1_H1_R1_H1.main_proof
