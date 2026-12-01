import OMAStatements.S_mo_311348

open OMA.S_mo_311348
open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace ClearingProof

private theorem mass_continuous (n : ℕ) : Continuous (mass n) := by
  unfold mass
  fun_prop

private theorem mass_derivative (n : ℕ) (x : ℝ) :
    HasDerivAt (mass (n + 1)) (mass n x - mass (n + 1) x) x := by
  have he : HasDerivAt (fun y : ℝ => Real.exp (-y)) (-Real.exp (-x)) x := by
    simpa using (hasDerivAt_id x).neg.exp
  have hp : HasDerivAt (fun y : ℝ => y ^ (n + 1)) (((n + 1 : ℕ) : ℝ) * x ^ n) x := by
    simpa only [Pi.pow_def, id_eq, mul_one, Nat.add_sub_cancel] using (hasDerivAt_id x).pow (n + 1)
  have hval : ((-Real.exp (-x)) * x ^ (n + 1) +
      Real.exp (-x) * (((n + 1 : ℕ) : ℝ) * x ^ n)) / ((n + 1).factorial : ℝ) =
        mass n x - mass (n + 1) x := by
    unfold mass
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    have hn : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hS : (n : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hn, hS]
    ring
  rw [← hval]
  exact (he.mul hp).div_const _

private theorem mass_integral (a : ℝ) (n : ℕ) :
    (∫ x : ℝ in 0..a, mass n x) =
      1 - Real.exp (-a) * ∑ j ∈ Finset.range (n + 1), a ^ j / (j.factorial : ℝ) := by
  induction n with
  | zero =>
    have hd (x : ℝ) : HasDerivAt (fun y : ℝ => -Real.exp (-y)) (mass 0 x) x := by
      have he : HasDerivAt (fun y : ℝ => Real.exp (-y)) (-Real.exp (-x)) x := by
        simpa using (hasDerivAt_id x).neg.exp
      have hn := he.neg
      change HasDerivAt (fun y : ℝ => -Real.exp (-y)) (-(-Real.exp (-x))) x at hn
      simpa [mass] using hn
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
      ((mass_continuous 0).intervalIntegrable 0 a)]
    simp
    ring
  | succ n ih =>
    have hint (k : ℕ) : IntervalIntegrable (mass k) volume 0 a :=
      (mass_continuous k).intervalIntegrable 0 a
    have hin := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ => mass_derivative n x) ((hint n).sub (hint (n + 1)))
    rw [intervalIntegral.integral_sub (hint n) (hint (n + 1)), ih] at hin
    have hz : mass (n + 1) 0 = 0 := by simp [mass]
    rw [hz, sub_zero] at hin
    rw [Finset.sum_range_succ, mul_add]
    have he : Real.exp (-a) * (a ^ (n + 1) / ((n + 1).factorial : ℝ)) = mass (n + 1) a := by
      rw [mass, mul_div_assoc]
    rw [he]
    linarith only [hin]

private theorem weight_formula (a : ℝ) (n : ℕ) : ageWeight a n = closedWeight a n := by
  rw [ageWeight, closedWeight, intervalIntegral.integral_div, mass_integral]

private theorem mark_sum (mean : ℝ) (variance : ℝ≥0) (n : ℕ) :
    marks mean variance n = gaussianReal ((n : ℝ) * mean) ((n : ℝ≥0) * variance) := by
  induction n with
  | zero => simp [marks, gaussianReal_zero_var]
  | succ n ih =>
    rw [marks, ih, gaussianReal_conv_gaussianReal]
    congr 1 <;> rw [Nat.cast_succ, add_mul, one_mul]

private theorem poisson_hasSum (x : ℝ) : HasSum (fun n => mass n x) 1 := by
  have h := (NormedSpace.expSeries_div_hasSum_exp x).mul_left (Real.exp (-x))
  have hfun : (fun n => mass n x) = fun n : ℕ => Real.exp (-x) * (x ^ n / (n.factorial : ℝ)) := by
    funext n
    rw [mass, mul_div_assoc]
  have he : Real.exp (-x) * NormedSpace.exp x = 1 := by
    rw [← Real.exp_eq_exp_ℝ, ← Real.exp_add, neg_add_cancel, Real.exp_zero]
  rw [hfun, ← he]
  exact h

private theorem weights_normalized (a : ℝ) (ha : 0 < a) :
    (∑' n : ℕ, ENNReal.ofReal (ageWeight a n)) = 1 := by
  have hmeas : MeasurableSet (Set.Ioc (0 : ℝ) a) := measurableSet_Ioc
  have hn (n : ℕ) : Continuous (fun x : ℝ => mass n x / a) :=
    (mass_continuous n).div_const _
  have hae (n : ℕ) :
      0 ≤ᵐ[volume.restrict (Set.Ioc (0 : ℝ) a)] (fun x => mass n x / a) := by
    filter_upwards [ae_restrict_mem hmeas] with x hx
    unfold mass
    have hx₀ : 0 ≤ x := hx.1.le
    positivity
  have hlin (n : ℕ) : ENNReal.ofReal (ageWeight a n) =
      ∫⁻ x : ℝ in Set.Ioc 0 a, ENNReal.ofReal (mass n x / a) := by
    rw [ageWeight, intervalIntegral.integral_of_le ha.le,
      ofReal_integral_eq_lintegral_ofReal ((hn n).intervalIntegrable 0 a).1 (hae n)]
  simp_rw [hlin]
  rw [← lintegral_tsum (fun n => (hn n).measurable.ennreal_ofReal.aemeasurable)]
  calc
    _ = ∫⁻ _x : ℝ in Set.Ioc 0 a, ENNReal.ofReal (1 / a) := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem hmeas] with x hx
      have hx₀ : 0 ≤ x := hx.1.le
      have hsum := (poisson_hasSum x).div_const a
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by unfold mass; positivity) hsum.summable,
        hsum.tsum_eq]
    _ = _ := by
      rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero,
        one_div, ENNReal.ofReal_inv_of_pos ha]
      exact ENNReal.inv_mul_cancel (by simp [ha]) ENNReal.ofReal_ne_top

theorem solution : type_of% @OMA.S_mo_311348.main := by
  intro a mean variance ha
  constructor
  · simp only [observed, weight_formula, mark_sum]
  · rw [observed, Measure.sum_apply _ MeasurableSet.univ]
    simp only [Measure.smul_apply, smul_eq_mul, mark_sum, measure_univ, mul_one]
    exact weights_normalized a ha

end ClearingProof

theorem OMA.solution : type_of% @OMA.S_mo_311348.main := ClearingProof.solution

