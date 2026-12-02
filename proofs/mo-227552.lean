import OMAStatements.S_mo_227552
import Mathlib

namespace OMA.H227552

open OMA.S_mo_227552

theorem zeta_ge (m : ℕ) (hm : 1 < m) : 1 ≤ ‖riemannZeta (m : ℂ)‖ := by
  rw [zeta_nat_eq_tsum_of_gt_one hm]
  have hs : Summable (fun n : ℕ => 1 / (n : ℝ) ^ m) := Real.summable_one_div_nat_pow.2 hm
  have h2 : (∑' n : ℕ, 1 / (n : ℂ) ^ m) = ((∑' n : ℕ, 1 / (n : ℝ) ^ m : ℝ) : ℂ) := by
    rw [Complex.ofReal_tsum]
    congr 1
    funext n
    push_cast
    rfl
  rw [h2, Complex.norm_real, Real.norm_eq_abs]
  have h1 : (1 : ℝ) ≤ ∑' n : ℕ, 1 / (n : ℝ) ^ m := by
    have h3 := hs.le_tsum 1 (fun j _ => by positivity)
    simpa using h3
  exact h1.trans (le_abs_self _)

theorem term_bound (x : ℂ) (j : ℕ) (R : ℝ) (hx : ‖x‖ ≤ R) :
    ‖term x j‖ ≤ R * (R ^ j / j.factorial) := by
  have hz := zeta_ge (2 * (j + 1)) (by omega)
  have hf : (0 : ℝ) < j.factorial := by exact_mod_cast j.factorial_pos
  have hR : 0 ≤ R := (norm_nonneg x).trans hx
  unfold term
  rw [norm_div, norm_mul, norm_pow, norm_neg, Complex.norm_natCast]
  have hden : (j.factorial : ℝ) ≤ (j.factorial : ℝ) * ‖riemannZeta ((2 * (j + 1) : ℕ) : ℂ)‖ :=
    le_mul_of_one_le_right hf.le hz
  calc ‖x‖ ^ (j + 1) / ((j.factorial : ℝ) * ‖riemannZeta ((2 * (j + 1) : ℕ) : ℂ)‖)
      ≤ ‖x‖ ^ (j + 1) / (j.factorial : ℝ) :=
        div_le_div_of_nonneg_left (by positivity) hf hden
    _ ≤ R ^ (j + 1) / (j.factorial : ℝ) := by
        gcongr
    _ = R * (R ^ j / j.factorial) := by ring

theorem summ (R : ℝ) : Summable (fun j : ℕ => R * (R ^ j / j.factorial)) :=
  (Real.summable_pow_div_factorial R).mul_left R

end OMA.H227552

open OMA.S_mo_227552 OMA.H227552 in
theorem OMA.solution : type_of% @OMA.S_mo_227552.main := by
  refine ⟨fun x => ?_, fun x => ?_⟩
  · exact Summable.of_norm_bounded (summ ‖x‖) (fun j => term_bound x j ‖x‖ le_rfl)
  · have hd : DifferentiableOn ℂ (fun w : ℂ => ∑' j : ℕ, term w j) (Metric.ball 0 (‖x‖ + 1)) := by
      refine Complex.differentiableOn_tsum_of_summable_norm (summ (‖x‖ + 1)) (fun j => ?_)
        Metric.isOpen_ball (fun j w hw => ?_)
      · unfold term
        fun_prop
      · refine term_bound w j (‖x‖ + 1) ?_
        have := mem_ball_zero_iff.1 hw
        exact this.le
    have hx : x ∈ Metric.ball (0 : ℂ) (‖x‖ + 1) := by
      rw [mem_ball_zero_iff]
      linarith
    have := (hd x hx).differentiableAt (Metric.isOpen_ball.mem_nhds hx)
    unfold Riesz
    exact this.neg
