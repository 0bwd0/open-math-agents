import OMAStatements.S_mo_247422
import Mathlib
open OMA.S_mo_247422 Real Filter Topology Asymptotics

theorem OMA.solution : type_of% @OMA.S_mo_247422.main := by
  intro h
  let a := 1 - exp (-eulerMascheroniConstant)
  have hg : 1 / 2 < eulerMascheroniConstant := one_half_lt_eulerMascheroniConstant
  have hlow : 1.6 < exp eulerMascheroniConstant := by
    have ht := Real.exp_one_gt_d9
    have hh := Real.exp_lt_exp.mpr hg
    have hsq : exp (1/2) * exp (1/2) = exp 1 := by rw [← exp_add]; norm_num
    nlinarith [exp_pos (1/2), exp_pos eulerMascheroniConstant]
  have ha : 0.375 < a := by
    dsimp [a]; rw [exp_neg]; have hi := (inv_lt_comm₀ (exp_pos eulerMascheroniConstant) (by norm_num : (0:ℝ) < 0.625)).2 (by norm_num; linarith only [hlow])
    linarith
  have hap : 0 < a := by linarith
  let r := (exp 1 * a)⁻¹
  have hp : 0 < exp 1 * a := mul_pos (exp_pos _) hap
  have hr : r < 1 := by
    dsimp [r]; apply inv_lt_one_of_one_lt₀
    nlinarith [mul_pos (sub_pos.mpr Real.exp_one_gt_d9) (sub_pos.mpr ha)]
  have hbd := isLittleO_iff.mp Stirling.factorial_isEquivalent_stirling.isLittleO (by norm_num : (0:ℝ) < 1)
  have hnat := h.comp tendsto_natCast_atTop_atTop
  have hsmall : Tendsto (fun n : ℕ => (n:ℝ) * r ^ n) atTop (𝓝 0) := by
    exact tendsto_self_mul_const_pow_of_abs_lt_one (by rwa [abs_of_pos (inv_pos.mpr hp)] : |r| < 1)
  have hlo := hnat.eventually_const_lt (by norm_num : (0.5:ℝ) < 1)
  have hsm := hsmall.eventually_lt_const (by norm_num : (0:ℝ) < 1/16)
  obtain ⟨n, hn, hl, hm, hn1⟩ := (hbd.and (hlo.and (hsm.and (eventually_ge_atTop 1)))).exists
  let s := √(2 * (n:ℝ) * π) * ((n:ℝ) / exp 1)^n
  change ‖(n.factorial : ℝ) - s‖ ≤ 1 * ‖s‖ at hn
  have hs0 : 0 ≤ s := by dsimp [s]; positivity
  simp only [Real.norm_eq_abs, abs_of_nonneg hs0, one_mul, abs_le] at hn
  change 0.5 < Gamma ((n:ℝ)+1) / line n ^ (n:ℝ) at hl
  rw [Gamma_nat_eq_factorial, rpow_natCast] at hl
  have hn0 : (1:ℝ) ≤ n := by exact_mod_cast hn1
  have hnp : (0:ℝ) < n := by linarith
  have hpos : 0 < line n := by change 0 < a * n + exp _; positivity
  have hlin : (a * n)^n ≤ (line n)^n := by apply pow_le_pow_left₀ (by positivity); dsimp [line,a]; linarith [exp_pos (-eulerMascheroniConstant)]
  have hsq : √(2*(n:ℝ)*π) ≤ 4*n := by
    apply Real.sqrt_le_iff.mpr; constructor <;> nlinarith [Real.pi_lt_four, mul_nonneg (sub_nonneg.mpr hn0) (le_of_lt hnp), mul_pos hnp (sub_pos.mpr Real.pi_lt_four)]
  have hl' := (lt_div_iff₀ (pow_pos hpos _)).mp hl
  have hu := hn.2
  dsimp [s] at hu
  have hh : 0.5 * (a * n)^n < 8 * n * ((n:ℝ)/exp 1)^n := by nlinarith [mul_le_mul_of_nonneg_right hsq (by positivity : 0 ≤ ((n:ℝ)/exp 1)^n)]
  have hid : ((n:ℝ)/exp 1)^n = (a*n)^n * r^n := by rw [← mul_pow]; congr 1; dsimp [r]; field_simp [ne_of_gt (exp_pos 1), ne_of_gt hap]
  rw [hid] at hh
  have hh' : 0.5 * (a * n)^n < (8 * (n * r^n)) * (a*n)^n := by convert hh using 1 <;> ring
  have := lt_of_mul_lt_mul_right hh' (by positivity)
  change (n:ℝ)*r^n < 1/16 at hm
  linarith
