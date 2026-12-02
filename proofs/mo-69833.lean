import OMAStatements.S_mo_69833
import Mathlib

namespace W281A

lemma key_small (y : ℝ) (hy : |y| ≤ Real.pi) :
    Real.sin y ^ 2 * (1 + y ^ 2 / 4) ≤ y ^ 2 := by
  have hpi := Real.pi_pos
  have h2 : y = 2 * (y / 2) := by ring
  have hs : Real.sin y = 2 * Real.sin (y / 2) * Real.cos (y / 2) := by
    rw [← Real.sin_two_mul]; ring_nf
  have hab := abs_le.mp hy
  have hc0 : 0 ≤ Real.cos (y / 2) :=
    Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith) (by linarith)
  have hc1 : Real.cos (y / 2) ≤ 1 / Real.sqrt ((y / 2) ^ 2 + 1) :=
    Real.cos_le_one_div_sqrt_sq_add_one (by linarith) (by linarith)
  have hq : 0 < (y / 2) ^ 2 + 1 := by positivity
  have hc2 : Real.cos (y / 2) ^ 2 * ((y / 2) ^ 2 + 1) ≤ 1 := by
    have h3 : Real.cos (y / 2) ^ 2 ≤ (1 / Real.sqrt ((y / 2) ^ 2 + 1)) ^ 2 :=
      pow_le_pow_left₀ hc0 hc1 2
    rw [div_pow, Real.sq_sqrt hq.le] at h3
    rw [le_div_iff₀ hq] at h3
    linarith
  have hs2 : Real.sin (y / 2) ^ 2 ≤ (y / 2) ^ 2 := Real.sin_sq_le_sq
  have hc3 : 0 ≤ Real.cos (y / 2) ^ 2 := sq_nonneg _
  rw [hs]
  have e : (2 * Real.sin (y / 2) * Real.cos (y / 2)) ^ 2 * (1 + y ^ 2 / 4)
      = 4 * Real.sin (y / 2) ^ 2 * (Real.cos (y / 2) ^ 2 * ((y / 2) ^ 2 + 1)) := by ring
  rw [e]
  have : 4 * Real.sin (y / 2) ^ 2 * (Real.cos (y / 2) ^ 2 * ((y / 2) ^ 2 + 1))
      ≤ 4 * Real.sin (y / 2) ^ 2 * 1 :=
    mul_le_mul_of_nonneg_left hc2 (by positivity)
  nlinarith

lemma key (x : ℝ) : Real.sinc (Real.pi * x) ^ 2 * (1 + x ^ 2) ≤ 1 := by
  have hpi := Real.pi_gt_three
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  have hy : Real.pi * x ≠ 0 := mul_ne_zero (by linarith) hx
  rw [Real.sinc_of_ne_zero hy, div_pow]
  have hpos : 0 < (Real.pi * x) ^ 2 := by positivity
  rw [div_mul_eq_mul_div, div_le_one hpos]
  rcases le_or_gt |x| 1 with h | h
  · have hy' : |Real.pi * x| ≤ Real.pi := by
      rw [abs_mul, abs_of_pos (by linarith : (0:ℝ) < Real.pi)]
      nlinarith [abs_nonneg x]
    have k := key_small (Real.pi * x) hy'
    have hp9 : 9 ≤ Real.pi ^ 2 := by nlinarith
    have : 1 + x ^ 2 ≤ 1 + (Real.pi * x) ^ 2 / 4 := by
      rw [mul_pow]; nlinarith [sq_nonneg x]
    nlinarith [sq_nonneg (Real.sin (Real.pi * x))]
  · have hs : Real.sin (Real.pi * x) ^ 2 ≤ 1 := by
      rw [sq_le_one_iff_abs_le_one]; exact Real.abs_sin_le_one _
    have hx2 : 1 < x ^ 2 := by
      have := sq_lt_sq' (by linarith [abs_nonneg x]) h
      rw [sq_abs] at this; simpa using this
    have hp9 : 9 ≤ Real.pi ^ 2 := by nlinarith
    rw [mul_pow]
    have h4 : 0 ≤ 1 + x ^ 2 := by positivity
    have h5 : Real.sin (Real.pi * x) ^ 2 * (1 + x ^ 2) ≤ 1 + x ^ 2 := by nlinarith
    nlinarith

lemma sum_le_prod {ι : Type*} (s : Finset ι) (a : ι → ℝ) (ha : ∀ i, 0 ≤ a i) :
    1 + ∑ i ∈ s, a i ≤ ∏ i ∈ s, (1 + a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.prod_insert hj]
    have h0 : 0 ≤ ∑ i ∈ s, a i := Finset.sum_nonneg (fun i _ => ha i)
    have := ha j
    nlinarith

end W281A

theorem OMA.solution : type_of% @OMA.S_mo_69833.main := by
  refine ⟨1, fun n ξ => ?_⟩
  unfold OMA.S_mo_69833.m
  set S := ∑ i, ξ i ^ 2 with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg (fun i _ => sq_nonneg _)
  have hP : (∏ i, Real.sinc (Real.pi * ξ i)) ^ 2 * (1 + S) ≤ 1 := by
    have h1 : 1 + S ≤ ∏ i, (1 + ξ i ^ 2) :=
      W281A.sum_le_prod _ _ (fun i => sq_nonneg _)
    have h2 : (∏ i, Real.sinc (Real.pi * ξ i)) ^ 2 * ∏ i, (1 + ξ i ^ 2) ≤ 1 := by
      rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
      apply Finset.prod_le_one
      · intro i _; positivity
      · intro i _; exact W281A.key (ξ i)
    have h3 : 0 ≤ (∏ i, Real.sinc (Real.pi * ξ i)) ^ 2 := sq_nonneg _
    nlinarith
  rw [← sq_le_one_iff_abs_le_one, mul_pow, Real.sq_sqrt hS0]
  nlinarith [sq_nonneg (∏ i, Real.sinc (Real.pi * ξ i))]
