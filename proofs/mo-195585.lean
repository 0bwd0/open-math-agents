import OMAStatements.S_mo_195585
import Mathlib

open MeasureTheory Set

private lemma hasSum_exp_sub_one_div (u t : ℝ) (ht : t ≠ 0) :
    HasSum (fun n : ℕ => u ^ (n + 1) * t ^ n / ((n + 1).factorial : ℝ))
      ((Real.exp (u * t) - 1) / t) := by
  have hexp : HasSum (fun n : ℕ => (u * t) ^ n / (n.factorial : ℝ)) (Real.exp (u * t)) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp (u * t)
  have h1 : HasSum (fun n : ℕ => (u * t) ^ (n + 1) / ((n + 1).factorial : ℝ))
      (Real.exp (u * t) - 1) := by
    rw [← hasSum_nat_add_iff' 1] at hexp
    simpa [Finset.sum_range_one] using hexp
  have h2 := h1.div_const t
  refine h2.congr_fun fun n => ?_
  rw [mul_pow, pow_succ]
  field_simp [ht]
  ring

private lemma hasSum_integrand (a x : ℝ) (ha : 0 < a) (hx0 : 0 < x) (hx1 : x < 1) :
    HasSum
      (fun n : ℕ =>
        -((1 + (-1 : ℝ) ^ (n + 1) * a) * (Real.log a) ^ (n + 1) / ((n + 1).factorial : ℝ)) *
          (x ^ n + (1 - x) ^ n))
      ((a ^ x - 1) * (a ^ (1 - x) - 1) / (x * (1 - x))) := by
  set u := Real.log a
  have hx_ne : x ≠ 0 := ne_of_gt hx0
  have h1x_ne : 1 - x ≠ 0 := sub_ne_zero.mpr (ne_of_gt hx1)
  have h1 := hasSum_exp_sub_one_div u x hx_ne
  have h2 := (hasSum_exp_sub_one_div (-u) x hx_ne).mul_left a
  have h3 := hasSum_exp_sub_one_div u (1 - x) h1x_ne
  have h4 := (hasSum_exp_sub_one_div (-u) (1 - x) h1x_ne).mul_left a
  have hsum := ((h1.add h2).add (h3.add h4)).neg
  have hfun : (fun n : ℕ =>
      -((u ^ (n + 1) * x ^ n / ((n + 1).factorial : ℝ) +
          a * ((-u) ^ (n + 1) * x ^ n / ((n + 1).factorial : ℝ))) +
        (u ^ (n + 1) * (1 - x) ^ n / ((n + 1).factorial : ℝ) +
          a * ((-u) ^ (n + 1) * (1 - x) ^ n / ((n + 1).factorial : ℝ))))) =
      (fun n : ℕ =>
        -((1 + (-1 : ℝ) ^ (n + 1) * a) * u ^ (n + 1) / ((n + 1).factorial : ℝ)) *
          (x ^ n + (1 - x) ^ n)) := by
    ext n
    have hneg : (-u) ^ (n + 1) = (-1 : ℝ) ^ (n + 1) * u ^ (n + 1) := by
      rw [neg_eq_neg_one_mul, mul_pow]
    rw [hneg]
    ring
  rw [hfun] at hsum
  have hval :
      -((Real.exp (u * x) - 1) / x + a * ((Real.exp (-u * x) - 1) / x) +
        ((Real.exp (u * (1 - x)) - 1) / (1 - x) +
          a * ((Real.exp (-u * (1 - x)) - 1) / (1 - x)))) =
      (a ^ x - 1) * (a ^ (1 - x) - 1) / (x * (1 - x)) := by
    have hax : a ^ x = Real.exp (u * x) := Real.rpow_def_of_pos ha x
    have ha1x : a ^ (1 - x) = Real.exp (u * (1 - x)) := Real.rpow_def_of_pos ha (1 - x)
    have ha_exp : a = Real.exp u := (Real.exp_log ha).symm
    have hmul1 : a * Real.exp (-u * x) = Real.exp (u * (1 - x)) := by
      rw [ha_exp, ← Real.exp_add]
      congr 1
      ring
    have hmul2 : a * Real.exp (-u * (1 - x)) = Real.exp (u * x) := by
      rw [ha_exp, ← Real.exp_add]
      congr 1
      ring
    have hmul3 : Real.exp (u * x) * Real.exp (u * (1 - x)) = a := by
      rw [← Real.exp_add, ha_exp]
      congr 1
      ring
    rw [hax, ha1x]
    field_simp [hx_ne, h1x_ne]
    simp only [← neg_mul]
    linear_combination
      -(1 - x) * hmul1 - x * hmul2 - hmul3
  rwa [hval] at hsum

private lemma integral_pow_add_one_sub_pow (δ : ℝ) (n : ℕ) :
    (∫ x in δ..1, (x ^ n + (1 - x) ^ n)) =
      (1 - δ ^ (n + 1) + (1 - δ) ^ (n + 1)) / (n + 1 : ℝ) := by
  have hi1 : IntervalIntegrable (fun x : ℝ => x ^ n) volume δ 1 :=
    (continuous_pow n).intervalIntegrable δ 1
  have hi2 : IntervalIntegrable (fun x : ℝ => (1 - x) ^ n) volume δ 1 :=
    ((continuous_const.sub continuous_id).pow n).intervalIntegrable δ 1
  rw [intervalIntegral.integral_add hi1 hi2]
  rw [integral_pow]
  have hsub : (∫ x in δ..1, (1 - x) ^ n) = ∫ x in (0 : ℝ)..(1 - δ), x ^ n := by
    simpa [sub_self] using
      (intervalIntegral.integral_comp_sub_left (fun x : ℝ => x ^ n) (1 : ℝ) (a := δ) (b := 1))
  rw [hsub, integral_pow, one_pow, zero_pow (Nat.succ_ne_zero n)]
  ring

theorem OMA.solution : type_of% @OMA.S_mo_195585.main := by
  intro a δ ha hδ0 hδ1
  set u := Real.log a
  set c : ℕ → ℝ := fun n =>
    -((1 + (-1 : ℝ) ^ (n + 1) * a) * u ^ (n + 1) / ((n + 1).factorial : ℝ))
  set F : ℕ → ℝ → ℝ := fun n x => c n * (x ^ n + (1 - x) ^ n)
  set f : ℝ → ℝ := fun x => (a ^ x - 1) * (a ^ (1 - x) - 1) / (x * (1 - x))
  have hle : δ ≤ 1 := le_of_lt hδ1
  rw [intervalIntegral.integral_of_le hle]
  have hmeas : ∀ n, AEStronglyMeasurable (F n) (volume.restrict (Ioc δ 1)) := by
    intro n
    fun_prop
  have hbound : ∀ n, ∀ᵐ x ∂(volume.restrict (Ioc δ 1)), ‖F n x‖ ≤ 2 * |c n| := by
    intro n
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    have hx0 : 0 ≤ x := le_trans (le_of_lt hδ0) (le_of_lt hx.1)
    have hx1 : x ≤ 1 := hx.2
    have h1x0 : 0 ≤ 1 - x := sub_nonneg.mpr hx1
    have h1x1 : 1 - x ≤ 1 := sub_le_self 1 hx0
    have hpow1 : x ^ n ≤ 1 := pow_le_one₀ hx0 hx1
    have hpow2 : (1 - x) ^ n ≤ 1 := pow_le_one₀ h1x0 h1x1
    have hpos : 0 ≤ x ^ n + (1 - x) ^ n := add_nonneg (pow_nonneg hx0 n) (pow_nonneg h1x0 n)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hpos]
    nlinarith [abs_nonneg (c n)]
  have hsummable_c : Summable (fun n => 2 * |c n|) := by
    have hexp_sum : Summable (fun n : ℕ => |u| ^ (n + 1) / ((n + 1).factorial : ℝ)) :=
      (Real.summable_pow_div_factorial |u|).comp_injective Nat.succ_injective
    refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_)
      (hexp_sum.mul_left (2 * (1 + a)))
    have h1 : |1 + (-1 : ℝ) ^ (n + 1) * a| ≤ 1 + a := by
      calc |1 + (-1 : ℝ) ^ (n + 1) * a|
          ≤ |1| + |(-1 : ℝ) ^ (n + 1) * a| := abs_add_le _ _
        _ = 1 + a := by
            rw [abs_one, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_pos ha]
    have hc : |c n| ≤ (1 + a) * (|u| ^ (n + 1) / ((n + 1).factorial : ℝ)) := by
      simp only [c, abs_neg, abs_div, abs_mul, abs_pow, Nat.abs_cast]
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_right h1 (by positivity)
    linarith
  have hbound_sum : ∀ᵐ _x ∂(volume.restrict (Ioc δ 1)), Summable (fun n => 2 * |c n|) :=
    Filter.Eventually.of_forall fun _ => hsummable_c
  have hbound_int : Integrable (fun _x : ℝ => ∑' n, 2 * |c n|) (volume.restrict (Ioc δ 1)) :=
    integrable_const _
  have hlim : ∀ᵐ x ∂(volume.restrict (Ioc δ 1)), HasSum (fun n => F n x) (f x) := by
    have hioo : Ioo δ 1 =ᵐ[volume] Ioc δ 1 := Ioo_ae_eq_Ioc
    rw [← Measure.restrict_congr_set hioo]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    exact hasSum_integrand a x ha (lt_trans hδ0 hx.1) hx.2
  have hmain := MeasureTheory.hasSum_integral_of_dominated_convergence
    (fun n _ => 2 * |c n|) hmeas hbound hbound_sum hbound_int hlim
  refine hmain.congr_fun fun n => ?_
  symm
  rw [← intervalIntegral.integral_of_le hle]
  change (∫ x in δ..1, c n * (x ^ n + (1 - x) ^ n)) = _
  rw [intervalIntegral.integral_const_mul, integral_pow_add_one_sub_pow]
  simp only [c]
  field_simp
