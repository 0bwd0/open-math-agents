import OMAStatements.S_mo_345963
import Mathlib
open OMA.S_mo_345963 Filter
private noncomputable abbrev E (m : ℕ) (x : ℝ) := Real.exp^[m] x
private lemma lower (m : ℕ) (x : ℝ) : x ≤ E m x := by
  induction m with
  | zero => exact le_rfl
  | succ m ih => rw [E, Function.iterate_succ_apply']; linarith [Real.add_one_le_exp (E m x)]
private lemma gap (m : ℕ) : 4 * E m 2 ≤ E m 8 := by
  induction m with
  | zero => norm_num [E]
  | succ m ih =>
    have h : E m 2 + 3 ≤ E m 8 := by linarith [lower m 2]
    have hh := Real.exp_le_exp.mpr h
    rw [Real.exp_add] at hh
    simp only [E, Function.iterate_succ_apply']
    nlinarith [Real.add_one_le_exp 3, Real.exp_pos (E m 2), mul_nonneg (le_of_lt (Real.exp_pos (E m 2))) (show 0 ≤ Real.exp 3 - 4 by linarith [Real.add_one_le_exp 3])]
private lemma squareGap (m : ℕ) : 4 * (E (m+1) 2)^2 ≤ E (m+1) 8 := by
  have h : E m 2 + E m 2 + 3 ≤ E m 8 := by linarith [gap m, lower m 2]
  have hh := Real.exp_le_exp.mpr h
  rw [Real.exp_add, Real.exp_add] at hh
  simp only [E, Function.iterate_succ_apply']
  nlinarith [mul_nonneg (sq_nonneg (Real.exp (E m 2))) (show 0 ≤ Real.exp 3 - 4 by linarith [Real.add_one_le_exp 3])]
private lemma logs (m : ℕ) (y : ℝ) (h : E m 2 ≤ y) : 2 ≤ Real.log^[m] y := by
  induction m generalizing y with
  | zero => exact h
  | succ m ih =>
    rw [E, Function.iterate_succ_apply'] at h
    rw [Function.iterate_succ_apply]
    apply ih
    simpa using Real.log_le_log (Real.exp_pos _) h

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_345963.main) := by
  intro H
  obtain ⟨l, hp, ht⟩ := H 2 (by decide) (-3)
  have hc := ht (0 : Fin 2)
  norm_num at hc
  have hu := hc.eventually_lt_const (show (1:ℝ) < 2 by norm_num)
  have hd := hc.eventually_const_lt (show (0:ℝ) < 1 by norm_num)
  obtain ⟨k, hk⟩ := eventually_atTop.mp (hu.and hd)
  let m := k+1
  obtain ⟨hu, hd⟩ := hk m (by dsimp [m]; omega)
  let x := l m 0
  have root := congrArg (Polynomial.eval x) (hp m)
  rw [Matrix.eval_charpoly, Matrix.det_fin_two] at root
  norm_num [A, Fin.prod_univ_two, Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply, Complex.cpow_neg, show (3:ℂ) = ((3:ℕ):ℂ) by norm_num, Complex.cpow_natCast, x] at root
  change (x - E m 1) * x - E m 1 * E m 8 = 0 at root
  have ha := lower m 1
  have hb := squareGap k
  change 4 * (E m 2)^2 ≤ E m 8 at hb
  have hc2 := (Real.exp_strictMono.iterate m).monotone (show (1:ℝ) ≤ 2 by norm_num)
  change E m 1 ≤ E m 2 at hc2
  have hx : E m 2 ≤ |x| := by
    by_contra! hn
    have hh := abs_lt.mp hn
    have h1 : x^2 < (E m 2)^2 := by nlinarith [mul_pos (sub_pos.mpr hh.2) (show 0 < E m 2 + x by linarith [hh.1])]
    have h2 : -(E m 2)^2 ≤ E m 1 * x := by nlinarith [mul_nonneg (show 0 ≤ E m 1 by linarith) (show 0 ≤ E m 2 + x by linarith [hh.1]), mul_nonneg (sub_nonneg.mpr hc2) (show 0 ≤ E m 2 by linarith)]
    nlinarith [mul_nonneg (show 0 ≤ E m 1 - 1 by linarith) (show 0 ≤ E m 8 by linarith [lower m 8]), sq_nonneg (E m 2)]
  have hy := logs m |x| hx
  change Real.sign x * Real.log^[m] |x| < 2 at hu
  change 0 < Real.sign x * Real.log^[m] |x| at hd
  rcases lt_trichotomy x 0 with h|h|h
  · rw [Real.sign_of_neg h] at hd; linarith
  · simp [h] at hd
  · rw [Real.sign_of_pos h] at hu; linarith
