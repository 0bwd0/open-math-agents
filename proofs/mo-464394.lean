import OMAStatements.S_mo_464394
import Mathlib
open Polynomial OMA.S_mo_464394

private lemma size_const (t : ℝ) : supSize (fun _ => t) = |t| := by
  simp [supSize]

private lemma small_quad (a h : ℝ) (hh : 0 < h) (hs : h < 1/(|a| + 1)) : |a| * h^2 ≤ 1 := by
  have hp : 0 < |a| + 1 := by positivity
  have hb := (lt_div_iff₀ hp).mp hs
  have hnon := mul_nonneg (abs_nonneg a) hh.le
  have h1 : h ≤ 1 := by nlinarith
  have h2 : |a| * h ≤ 1 := by nlinarith
  calc |a| * h^2 = (|a| * h)*h := by ring
       _ ≤ 1*1 := mul_le_mul h2 h1 hh.le zero_le_one
       _ = 1 := by norm_num

theorem OMA.solution : type_of% @OMA.S_mo_464394.main := by
  let t := fun f : ℝ[X] => (f.coeff 2)^2
  let F := fun f : ℝ[X] => f.coeff 0
  let A := fun (h : ℝ) (f : ℝ[X]) => F f + t f*h^2*(1 + min 1 (|F f| * h^2))
  refine ⟨F, A, fun f _ => t f, t, fun f => t f * |F f|, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b x
    simp [t, coeff_C, coeff_mul_X]
  · intro f hf
    simp
  · intro f hf h hh
    have ht : 0 ≤ t f := sq_nonneg _
    have hm : 0 ≤ min 1 (|F f| * h^2) := le_min zero_le_one (by positivity)
    rw [size_const, abs_of_nonneg ht]
    dsimp only [A]
    rw [add_sub_cancel_left, abs_of_nonneg (by positivity)]
    have hb := mul_le_mul_of_nonneg_left (min_le_left 1 (|F f| * h^2)) (mul_nonneg ht (sq_nonneg h))
    nlinarith
  · intro f hf
    refine ⟨1/(|F f| + 1), by positivity, ?_⟩
    intro h hh hs
    dsimp only [A]
    rw [min_eq_right (small_quad _ _ hh hs)]
    ring
  · rintro ⟨K, hK, hk⟩
    let a := 4*K+1
    let f : ℝ[X] := C a + X^2
    have hd : f.natDegree ≤ 2 := by
      apply natDegree_add_le_of_degree_le <;> simp
    have hf : F f = a := by simp [F, f, coeff_X_pow]
    have ht : t f = 1 := by simp [t, f, coeff_C, coeff_X_pow]
    obtain ⟨δ, hδ, hb⟩ := hk f hd
    let h := min δ (1/(|a| + 1))/2
    have hm : 0 < min δ (1/(|a| + 1)) := lt_min hδ (by positivity)
    have hh : 0 < h := by dsimp [h]; positivity
    have hs : h < 1/(|a| + 1) := by dsimp [h]; linarith [min_le_right δ (1/(|a| + 1))]
    have hδ' : h < δ := by dsimp [h]; linarith [min_le_left δ (1/(|a| + 1))]
    have H := hb h hh hδ'
    simp only [rom, A, ht, hf, size_const, abs_one, mul_one, one_mul] at H
    rw [min_eq_right (small_quad a h hh hs), min_eq_right (small_quad a (h/2) (by positivity) (by linarith))] at H
    have ha : 0 ≤ a := by dsimp [a]; linarith
    rw [abs_of_nonneg ha] at H
    have H' := (abs_le.mp H).1
    dsimp [a] at H'
    nlinarith [show 0 < h^4 by positivity]
