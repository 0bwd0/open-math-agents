import OMAStatements.S_mo_109906
import Mathlib

open Polynomial OMA.S_mo_109906

private lemma coeff_laguerre1 (d k : ℕ) :
    (laguerre1 d).coeff k =
      ((-1 : ℝ) ^ k * ((d + 1).choose (k + 1) : ℝ)) / (k.factorial : ℝ) := by
  unfold laguerre1
  rw [finsetSum_coeff]
  simp only [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq (Finset.range (d + 1)) k]
  by_cases hk : k ∈ Finset.range (d + 1)
  · rw [if_pos hk]
    have hkd : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hchoose : (d + 1).choose (d - k) = (d + 1).choose (k + 1) := by
      rw [← Nat.choose_symm (by omega : k + 1 ≤ d + 1)]
      congr 1
      omega
    rw [hchoose]
  · rw [if_neg hk]
    have hlt : d + 1 < k + 1 := by
      have : ¬ k < d + 1 := by simpa [Finset.mem_range] using hk
      omega
    rw [Nat.choose_eq_zero_of_lt hlt]
    simp

private lemma laguerre1_zero : laguerre1 0 = 1 := by
  ext k
  rw [coeff_laguerre1]
  cases k with
  | zero => simp
  | succ k =>
    rw [Nat.choose_eq_zero_of_lt (by omega)]
    simp [coeff_one]

private lemma laguerre1_one : laguerre1 1 = C 2 - X := by
  ext k
  rw [coeff_laguerre1]
  cases k with
  | zero => simp
  | succ k =>
    cases k with
    | zero => simp
    | succ k =>
      rw [Nat.choose_eq_zero_of_lt (by omega)]
      simp [coeff_X]

private lemma laguerre1_recurrence (m : ℕ) :
    C ((m + 2 : ℕ) : ℝ) * (laguerre1 (m + 2) + laguerre1 m) =
      (C (2 * ((m + 2 : ℕ) : ℝ)) - X) * laguerre1 (m + 1) := by
  ext j
  simp only [coeff_C_mul, coeff_add, sub_mul, coeff_sub]
  cases j with
  | zero =>
    simp only [coeff_laguerre1, Nat.zero_add, pow_zero, one_mul, Nat.choose_one_right,
      Nat.factorial_zero, Nat.cast_one, div_one, coeff_X_mul_zero, sub_zero]
    push_cast
    ring
  | succ i =>
    simp only [coeff_X_mul, coeff_laguerre1]
    have hfac : ((i + 1).factorial : ℝ) = ((i + 1 : ℕ) : ℝ) * (i.factorial : ℝ) := by
      rw [Nat.factorial_succ]
      push_cast
      ring
    have hfac_ne : (i.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
    have hi_ne : ((i + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero i)
    have h1 : (m + 3).choose (i + 2) = (m + 2).choose (i + 2) + (m + 2).choose (i + 1) := by
      rw [Nat.choose_succ_succ, add_comm]
    have h2 : (m + 2).choose (i + 2) = (m + 1).choose (i + 2) + (m + 1).choose (i + 1) := by
      rw [Nat.choose_succ_succ, add_comm]
    have h3 : (m + 2).choose (i + 1) = (m + 1).choose (i + 1) + (m + 1).choose i := by
      rw [Nat.choose_succ_succ, add_comm]
    have h4 : (m + 2) * (m + 1).choose i = (i + 1) * (m + 2).choose (i + 1) := by
      have := Nat.add_one_mul_choose_eq (m + 1) i
      linarith
    have h1R : ((m + 3).choose (i + 2) : ℝ) =
        ((m + 2).choose (i + 2) : ℝ) + ((m + 2).choose (i + 1) : ℝ) := by exact_mod_cast h1
    have h2R : ((m + 2).choose (i + 2) : ℝ) =
        ((m + 1).choose (i + 2) : ℝ) + ((m + 1).choose (i + 1) : ℝ) := by exact_mod_cast h2
    have h3R : ((m + 2).choose (i + 1) : ℝ) =
        ((m + 1).choose (i + 1) : ℝ) + ((m + 1).choose i : ℝ) := by exact_mod_cast h3
    have h4R : ((m + 2 : ℕ) : ℝ) * ((m + 1).choose i : ℝ) =
        ((i + 1 : ℕ) : ℝ) * ((m + 2).choose (i + 1) : ℝ) := by exact_mod_cast h4
    rw [hfac, pow_succ]
    field_simp [hfac_ne, hi_ne]
    nlinarith [h1R, h2R, h3R, h4R]

private lemma laguerre1_deriv_identity (d : ℕ) :
    X * (laguerre1 (d + 1)).derivative =
      C ((d + 1 : ℕ) : ℝ) * laguerre1 (d + 1) - C ((d + 2 : ℕ) : ℝ) * laguerre1 d := by
  ext j
  simp only [coeff_sub, coeff_C_mul]
  cases j with
  | zero =>
    simp only [coeff_X_mul_zero, coeff_laguerre1, Nat.zero_add, pow_zero, one_mul,
      Nat.choose_one_right, Nat.factorial_zero, Nat.cast_one, div_one]
    push_cast
    ring
  | succ i =>
    rw [coeff_X_mul, coeff_derivative, coeff_laguerre1, coeff_laguerre1]
    have hfac_ne : ((i + 1).factorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (i + 1))
    have h1 : (d + 2).choose (i + 2) = (d + 1).choose (i + 2) + (d + 1).choose (i + 1) := by
      rw [Nat.choose_succ_succ, add_comm]
    have h2 : (d + 2) * (d + 1).choose (i + 1) = (i + 2) * (d + 2).choose (i + 2) := by
      have := Nat.add_one_mul_choose_eq (d + 1) (i + 1)
      linarith
    have h1R : ((d + 2).choose (i + 2) : ℝ) =
        ((d + 1).choose (i + 2) : ℝ) + ((d + 1).choose (i + 1) : ℝ) := by exact_mod_cast h1
    have h2R : ((d + 2 : ℕ) : ℝ) * ((d + 1).choose (i + 1) : ℝ) =
        ((i + 2 : ℕ) : ℝ) * ((d + 2).choose (i + 2) : ℝ) := by exact_mod_cast h2
    have hcast : ((d + 2 : ℕ) : ℝ) = ((d + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
    have hicast : ((i + 2 : ℕ) : ℝ) = (i : ℝ) + 2 := by push_cast; ring
    have hda : d + 1 + 1 = d + 2 := rfl
    have hia : i + 1 + 1 = i + 2 := rfl
    rw [hda, hia]
    field_simp [hfac_ne]
    nlinarith [h1R, h2R, hcast, hicast]

private lemma christoffel_darboux (d : ℕ) :
    (laguerre1 d).derivative * laguerre1 (d + 1) -
      (laguerre1 (d + 1)).derivative * laguerre1 d =
      ∑ k ∈ Finset.range (d + 1), C (1 / ((k + 1 : ℕ) : ℝ)) * (laguerre1 k) ^ 2 := by
  induction d with
  | zero =>
    simp [laguerre1_zero, laguerre1_one]
  | succ m ih =>
    rw [Finset.sum_range_succ, ← ih]
    have hrec := laguerre1_recurrence m
    have hrec_deriv :
        C ((m + 2 : ℕ) : ℝ) *
          ((laguerre1 (m + 2)).derivative + (laguerre1 m).derivative) =
          -laguerre1 (m + 1) +
            (C (2 * ((m + 2 : ℕ) : ℝ)) - X) * (laguerre1 (m + 1)).derivative := by
      have h := congrArg Polynomial.derivative hrec
      simp only [derivative_mul, derivative_add, derivative_sub, derivative_C, derivative_X,
        zero_mul, zero_add, zero_sub, neg_one_mul] at h
      exact h
    have hc_ne : (C ((m + 2 : ℕ) : ℝ) : ℝ[X]) ≠ 0 := by
      rw [ne_eq, C_eq_zero]
      exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero (m + 1))
    apply mul_left_cancel₀ hc_ne
    have hc_inv : C ((m + 2 : ℕ) : ℝ) * C (1 / ((m + 2 : ℕ) : ℝ)) = 1 := by
      have hne : ((m + 2 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero (m + 1))
      rw [← map_mul, mul_one_div_cancel hne, map_one]
    linear_combination
      (laguerre1 (m + 1)).derivative * hrec - laguerre1 (m + 1) * hrec_deriv -
        (laguerre1 (m + 1)) ^ 2 * hc_inv

private lemma root_deriv_sq_identity (n : ℕ) (r : ℝ) (hr : (laguerre1 (n + 1)).eval r = 0) :
    r * ((laguerre1 (n + 1)).derivative.eval r) ^ 2 =
      ((n + 2 : ℕ) : ℝ) *
        ∑ k ∈ Finset.range (n + 1), (1 / ((k + 1 : ℕ) : ℝ)) * ((laguerre1 k).eval r) ^ 2 := by
  have hd := congrArg (Polynomial.eval r) (laguerre1_deriv_identity n)
  simp only [eval_mul, eval_X, eval_sub, eval_C, hr, mul_zero, zero_sub] at hd
  have hcd := congrArg (Polynomial.eval r) (christoffel_darboux n)
  simp only [eval_sub, eval_mul, hr, mul_zero, zero_sub, eval_finsetSum, eval_C, eval_pow] at hcd
  linear_combination
    (laguerre1 (n + 1)).derivative.eval r * hd + ((n + 2 : ℕ) : ℝ) * hcd

theorem OMA.solution : type_of% @OMA.S_mo_109906.main := by
  intro d hd r hr
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hd
  have hident := root_deriv_sq_identity n r hr
  have h0_mem : 0 ∈ Finset.range (n + 1) := Finset.mem_range.mpr (Nat.succ_pos n)
  have hterm_nonneg : ∀ k ∈ Finset.range (n + 1),
      0 ≤ (1 / ((k + 1 : ℕ) : ℝ)) * ((laguerre1 k).eval r) ^ 2 := by
    intro k _
    positivity
  have hsum_ge_one :
      1 ≤ ∑ k ∈ Finset.range (n + 1), (1 / ((k + 1 : ℕ) : ℝ)) * ((laguerre1 k).eval r) ^ 2 := by
    have hle := Finset.single_le_sum hterm_nonneg h0_mem
    simpa [laguerre1_zero] using hle
  have hr_pos : 0 < r := by
    have hrhs_pos : 0 < r * ((laguerre1 (n + 1)).derivative.eval r) ^ 2 := by
      rw [hident]
      have hn : (0 : ℝ) < ((n + 2 : ℕ) : ℝ) := by positivity
      nlinarith
    by_contra hle
    push Not at hle
    have hsq : 0 ≤ ((laguerre1 (n + 1)).derivative.eval r) ^ 2 := sq_nonneg _
    nlinarith
  cases n with
  | zero =>
    have hderiv : (laguerre1 1).derivative.eval r = -1 := by
      simp [laguerre1_one]
    rw [hderiv, abs_neg, abs_one, ge_iff_le, Real.sqrt_le_one]
    have hsq6 : Real.sqrt 6 ≤ 5 / 2 := by
      rw [Real.sqrt_le_left (by norm_num)]
      norm_num
    push_cast
    linarith
  | succ m =>
    have hsub : ({0, 1} : Finset ℕ) ⊆ Finset.range (m + 2) := by
      intro k hk
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      rw [Finset.mem_range]
      omega
    have hsum_ge :
        1 + (1 / 2 : ℝ) * (2 - r) ^ 2 ≤
          ∑ k ∈ Finset.range (m + 2), (1 / ((k + 1 : ℕ) : ℝ)) * ((laguerre1 k).eval r) ^ 2 := by
      have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun k hk _ => hterm_nonneg k hk)
      have hpair :
          ∑ k ∈ ({0, 1} : Finset ℕ), (1 / ((k + 1 : ℕ) : ℝ)) * ((laguerre1 k).eval r) ^ 2 =
            1 + (1 / 2 : ℝ) * (2 - r) ^ 2 := by
        rw [Finset.sum_pair (by decide : (0 : ℕ) ≠ 1)]
        simp only [laguerre1_zero, laguerre1_one, eval_one, eval_sub, eval_C, eval_X]
        norm_num
      linarith
    have hquad : (Real.sqrt 6 - 2) * r ≤ 1 + (1 / 2 : ℝ) * (2 - r) ^ 2 := by
      have hsq : 0 ≤ (r - Real.sqrt 6) ^ 2 := sq_nonneg _
      have h6 : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
      nlinarith
    have hderiv_sq :
        (Real.sqrt 6 - 2) * (((m + 1 + 1 : ℕ) : ℝ) + 1) ≤
          ((laguerre1 (m + 1 + 1)).derivative.eval r) ^ 2 := by
      have hcast : (((m + 1 + 1 : ℕ) : ℝ) + 1) = ((m + 1 + 2 : ℕ) : ℝ) := by
        push_cast
        ring
      rw [hcast]
      have hmul :
          r * ((Real.sqrt 6 - 2) * ((m + 1 + 2 : ℕ) : ℝ)) ≤
            r * ((laguerre1 (m + 1 + 1)).derivative.eval r) ^ 2 := by
        rw [hident]
        have hn_pos : (0 : ℝ) < ((m + 1 + 2 : ℕ) : ℝ) := by positivity
        nlinarith
      exact le_of_mul_le_mul_left hmul hr_pos
    have hsqrt := Real.sqrt_le_sqrt hderiv_sq
    rwa [Real.sqrt_sq_eq_abs] at hsqrt
