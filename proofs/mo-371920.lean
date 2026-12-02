import OMAStatements.S_mo_371920
import Mathlib

namespace OMA.W265_371920

open MeasureTheory Filter Topology

lemma integrable_h : Integrable (fun t : ℝ => Real.exp (-t ^ 4)) := by
  have hg := (integrable_exp_neg_mul_sq (b := 1) one_pos).const_mul (Real.exp 1)
  refine hg.mono' (by fun_prop) (Eventually.of_forall fun t => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  nlinarith [sq_nonneg (t ^ 2 - 1), sq_nonneg t]

noncomputable def cc : ℝ := (∫ t : ℝ, Real.exp (-t ^ 4))⁻¹

lemma I_pos : 0 < ∫ t : ℝ, Real.exp (-t ^ 4) := integral_exp_pos integrable_h

lemma cc_pos : 0 < cc := inv_pos.mpr I_pos

noncomputable def h0 (t : ℝ) : ℝ := cc * Real.exp (-t ^ 4)

lemma h0_int : Integrable h0 := integrable_h.const_mul cc

lemma h0_one : ∫ t, h0 t = 1 := by
  unfold h0; rw [integral_const_mul, cc]; exact inv_mul_cancel₀ I_pos.ne'

noncomputable def ff (k : ℕ) (x y : ℝ) : ℝ := ((k : ℝ) + 1) * h0 (((k : ℝ) + 1) * (x - y))

lemma ff_int (k : ℕ) (x : ℝ) : Integrable (ff k x) ∧ ∫ y, ff k x y = 1 := by
  have hk : ((k : ℝ) + 1) ≠ 0 := by positivity
  have i1 : Integrable (fun u => h0 (((k : ℝ) + 1) * u)) := h0_int.comp_mul_left' hk
  constructor
  · exact (i1.comp_sub_left x).const_mul _
  · unfold ff
    rw [integral_const_mul]
    rw [integral_sub_left_eq_self (fun u => h0 (((k : ℝ) + 1) * u)) volume x]
    rw [Measure.integral_comp_mul_left, h0_one, smul_eq_mul, mul_one, abs_inv,
      abs_of_pos (by positivity : (0:ℝ) < (k : ℝ) + 1)]
    exact mul_inv_cancel₀ hk

lemma decay : Tendsto (fun x : ℝ => ‖x‖ ^ Module.finrank ℝ ℝ * h0 x) (Bornology.cobounded ℝ)
    (𝓝 0) := by
  have e : (fun x : ℝ => ‖x‖ ^ Module.finrank ℝ ℝ * h0 x) =
      (fun r : ℝ => cc * (r * Real.exp (-r ^ 4))) ∘ norm := by
    funext x
    simp only [Function.comp, Module.finrank_self, pow_one, h0]
    have : ‖x‖ ^ 4 = x ^ 4 := by
      rw [Real.norm_eq_abs, show (4:ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]
    rw [this]; ring
  rw [e]
  refine Tendsto.comp ?_ tendsto_norm_cobounded_atTop
  rw [show (0:ℝ) = cc * 0 by ring]
  refine Tendsto.const_mul _ ?_
  have h1 := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1 ?_ ?_
  · filter_upwards [eventually_ge_atTop (0:ℝ)] with r hr
    positivity
  · filter_upwards [eventually_ge_atTop (1:ℝ)] with r hr
    rw [pow_one]
    apply mul_le_mul_of_nonneg_left _ (by linarith)
    apply Real.exp_le_exp.mpr
    nlinarith [pow_le_pow_right₀ hr (show 1 ≤ 4 by norm_num), pow_one r]

lemma conv (x : ℝ) (φ : ℝ → ℝ) (hφ : ∀ n : ℕ, ContDiff ℝ n φ) (hc : HasCompactSupport φ) :
    Tendsto (fun k : ℕ => ∫ y, ff k x y * φ y) atTop (𝓝 (φ x)) := by
  have hcont : Continuous φ := (hφ 1).continuous
  have hint : Integrable φ := hcont.integrable_of_hasCompactSupport hc
  have T := tendsto_integral_comp_smul_smul_of_integrable' (μ := volume)
    (fun t => (mul_pos cc_pos (Real.exp_pos _)).le) h0_one decay hint hcont.continuousAt (x₀ := x)
  have T2 : Tendsto (fun k : ℕ => (k : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  refine (T.comp T2).congr ?_
  intro k
  simp only [Function.comp, Module.finrank_self, pow_one, smul_eq_mul, ff, h0]

lemma mixed_zero (k : ℕ) (x : ℝ) : OMA.S_mo_371920.mixedLogDeriv ff k x = 0 := by
  set a : ℝ := (k : ℝ) + 1 with ha
  have hapos : 0 < a := by positivity
  have hlog : ∀ s y, Real.log (ff k s y) = Real.log (a * cc) + (-(a * (s - y)) ^ 4) := by
    intro s y
    simp only [ff, h0]
    rw [← mul_assoc, Real.log_mul (mul_pos (by positivity) cc_pos).ne' (Real.exp_pos _).ne',
      Real.log_exp]
  have inner : ∀ y, deriv (fun s => Real.log (ff k s y)) x = -(4 * a * (a * (x - y)) ^ 3) := by
    intro y
    simp_rw [hlog]
    have hd : HasDerivAt (fun s => Real.log (a * cc) + (-(a * (s - y)) ^ 4))
        (-(4 * a * (a * (x - y)) ^ 3)) x := by
      have h1 : HasDerivAt (fun s => a * (s - y)) a x := by
        simpa using ((hasDerivAt_id x).sub_const y).const_mul a
      have h2 : HasDerivAt (fun s => Real.log (a * cc) + (-(a * (s - y)) ^ 4))
          (-(((4:ℕ):ℝ) * (a * (x - y)) ^ (4 - 1) * a)) x :=
        (h1.pow 4).neg.const_add (Real.log (a * cc))
      convert h2 using 1
      push_cast; ring
    exact hd.deriv
  unfold OMA.S_mo_371920.mixedLogDeriv
  simp_rw [inner]
  have hd : HasDerivAt (fun y => -(4 * a * (a * (x - y)) ^ 3)) 0 x := by
    have h1 : HasDerivAt (fun y => a * (x - y)) (-a) x := by
      simpa using ((hasDerivAt_id x).const_sub x).const_mul a
    have h2 : HasDerivAt (fun y => -(4 * a * (a * (x - y)) ^ 3))
        (-(4 * a * (((3:ℕ):ℝ) * (a * (x - x)) ^ (3 - 1) * -a))) x :=
      ((h1.pow 3).const_mul (4 * a)).neg
    convert h2 using 1
    simp
  exact hd.deriv

end OMA.W265_371920

open OMA.W265_371920 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_371920.main) := by
  intro H
  have hS := H ff
    (fun k => by unfold ff h0; fun_prop)
    (fun k x y => by unfold ff h0; have := cc_pos; positivity)
    ff_int conv
  apply hS
  convert Set.finite_empty
  ext k
  simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
  intro K _ hK hae
  simp only [mixed_zero, ne_eq, not_true_eq_false, imp_false] at hae
  exact hK.ne' (MeasureTheory.measure_eq_zero_iff_ae_notMem.mpr hae)
