import OMAStatements.S_mo_453452
import Mathlib

open OMA.S_mo_453452 Filter PowerSeries

private lemma opposite (u v a : ZMod 2) (h : u ≠ v) :
    (if u = a then 1 else 0) + (if v = a then 1 else 0) = (1 : ℕ) := by
  revert h; revert a v u; decide

theorem OMA.solution : type_of% @OMA.S_mo_453452.main := by
  intro f g _ _ hg h0 hf
  let s := f * g
  have he : s - X^2 * s = f := by
    calc
      _ = f * ((1-X^2)*g) := by dsimp [s]; ring
      _ = _ := by rw [hg, mul_one]
  have recu (n : ℕ) : coeff (n+2) s - coeff n s = coeff (n+2) f := by
    simpa only [map_sub, coeff_X_pow_mul] using congrArg (coeff (n+2)) he
  have hd (k : ℕ) : coeff (2*k) s ≠ coeff (2*k+1) s := by
    induction k with
    | zero =>
      have z := congrArg (coeff 0) he
      have o := congrArg (coeff 1) he
      simp [pow_two, mul_assoc, coeff_succ_X_mul] at z o
      simpa [z, o] using h0
    | succ k ih =>
      have h := hf (k+1) (by omega)
      have h1 := recu (2*k)
      have h2 := recu (2*k+1)
      intro hn
      apply ih
      rw [Nat.mul_succ] at hn h
      rw [show 2*k+1+2 = 2*k+2+1 by omega] at h2
      linear_combination -h1 + h2 - h + hn
  intro a
  let C (n : ℕ) := ((Finset.range n).filter (fun i => coeff i s = a)).card
  have step (n : ℕ) : C (n+1) = C n + (if coeff n s = a then 1 else 0) := by
    classical
    by_cases h : coeff n s = a <;> simp [C, Finset.range_add_one, Finset.filter_insert, h]
  have evenC (k : ℕ) : C (2*k) = k := by
    induction k with
    | zero => simp [C]
    | succ k ih =>
      rw [Nat.mul_succ, show 2*k+2 = (2*k+1)+1 by omega, step, step, ih, Nat.add_assoc,
        opposite _ _ _ (hd k)]
  have bound (n : ℕ) : 2*C n ≤ n+1 ∧ n ≤ 2*C n+1 := by
    have h := evenC (n/2)
    by_cases e : n = 2*(n/2)
    · rw [← e] at h; omega
    · have o : n = 2*(n/2)+1 := by omega
      have h' := step (2*(n/2))
      rw [← o, h] at h'
      split at h' <;> omega
  change Tendsto (fun n : ℕ => (C n : ℝ) / n) atTop (nhds (1 / (2:ℝ)))
  apply tendsto_iff_dist_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg)
    (g := fun n : ℕ => (1:ℝ) / n)
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have hp : (0:ℝ) < n := by exact_mod_cast hn
    have h1 : 2*(C n : ℝ) ≤ (n:ℝ)+1 := by exact_mod_cast (bound n).1
    have h2 : (n:ℝ) ≤ 2*(C n : ℝ)+1 := by exact_mod_cast (bound n).2
    rw [Real.dist_eq, abs_le]
    constructor <;> field_simp <;> linarith
  · exact tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
