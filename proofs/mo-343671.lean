import OMAStatements.S_mo_343671
import Mathlib
open OMA.S_mo_343671
private lemma recover (n : ℕ) (hn : 0 < n) : A n = c * (n : ℝ)^2 + n * R n := by
  unfold R
  have h : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  field_simp
  <;> ring

theorem OMA.solution : type_of% @OMA.S_mo_343671.main := by
  rintro ⟨K, hK, many⟩
  refine ⟨K/4, by positivity, ?_⟩
  intro N
  obtain ⟨M, hM⟩ := exists_nat_gt (Real.exp (Real.exp (4*c/K)))
  obtain ⟨n, hn, hlarge⟩ := many (max N M + 3)
  cases n with
  | zero => omega
  | succ m =>
    have hm : 1 < m := by omega
    have hr : (1 : ℝ) < m := by exact_mod_cast hm
    have hnext : (0 : ℝ) < (m+1 : ℕ) := by positivity
    have hcast : (M : ℝ) ≤ (m+1 : ℕ) := by exact_mod_cast (show M ≤ m+1 by omega)
    have hlog := Real.log_le_log (Real.exp_pos _) (hM.le.trans hcast)
    rw [Real.log_exp] at hlog
    have hlog' := Real.log_le_log (Real.exp_pos _) hlog
    rw [Real.log_exp] at hlog'
    change 4*c/K ≤ L (m+1) at hlog'
    have hmain := (div_le_iff₀ hK).mp hlog'
    have hmono : L m ≤ L (m+1) := Real.log_le_log (Real.log_pos hr) (Real.log_le_log (by linarith) (by push_cast; linarith))
    by_contra! h
    have h1 := h m (by omega)
    have h2 := h (m+1) (by omega)
    have h1' : |R m| < K/4 * L (m+1) := h1.trans_le (mul_le_mul_of_nonneg_left hmono (by positivity))
    have jump : A (m+1) - A m = (-1 : ℝ)^(m+1) * sigma (m+1) := by simp [A, Finset.sum_range_succ]
    have hj := congrArg abs jump
    have hs : 0 ≤ sigma (m+1) := by unfold sigma; positivity
    rw [abs_mul, abs_neg_one_pow, one_mul, abs_of_nonneg hs] at hj
    have hc : 0 ≤ c := by unfold c; positivity
    rw [recover (m+1) (by omega), recover m (by omega)] at hj
    push_cast at hj hlarge hnext
    have hid : c * ((m:ℝ)+1)^2 + (m+1)*R (m+1) - (c*(m:ℝ)^2 + m*R m) = c*(2*m+1) + (((m:ℝ)+1)*R (m+1) - m*R m) := by ring
    rw [hid] at hj
    have hb := (abs_add_le (c*(2*(m:ℝ)+1)) (((m:ℝ)+1)*R (m+1) - m*R m)).trans (add_le_add (le_refl _) (abs_sub _ _))
    rw [abs_of_nonneg (show 0 ≤ c*(2*(m:ℝ)+1) by positivity), abs_mul, abs_mul, abs_of_nonneg hnext.le, abs_of_nonneg (by positivity : 0 ≤ (m:ℝ)), hj] at hb
    have b1 := mul_lt_mul_of_pos_left h1' (show (0:ℝ) < m by positivity)
    have b2 := mul_lt_mul_of_pos_left h2 hnext
    have b3 := mul_le_mul_of_nonneg_left hmain hnext.le
    have hL : 0 ≤ L (m+1) := (by positivity : 0 ≤ 4*c/K).trans hlog'
    nlinarith [mul_nonneg hK.le hL]
