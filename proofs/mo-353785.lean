import OMAStatements.S_mo_353785
import Mathlib

open Filter MeasureTheory OMA.S_mo_353785
open scoped Topology

private noncomputable def targetFn (x : ℝ) : ℝ :=
  (4 / Real.pi) * Real.sin (2 * Real.pi * x)

private noncomputable def diffR (N : ℕ) (x : ℝ) : ℝ :=
  partialSum N x - targetFn x

private noncomputable def diffC (N : ℕ) (x : ℝ) : ℂ :=
  (diffR N x : ℂ)

private lemma squareWave_add_nat (x : ℝ) (j : ℕ) :
    squareWave (x + (j : ℝ)) = squareWave x := by
  simp [squareWave, Int.fract_add_natCast]

private lemma measurable_squareWave : Measurable squareWave := by
  unfold squareWave
  refine Measurable.ite ?_ measurable_const (Measurable.ite ?_ measurable_const measurable_const)
  · exact (measurableSet_eq_fun measurable_fract measurable_const).union
      (measurableSet_eq_fun measurable_fract measurable_const)
  · exact measurableSet_lt measurable_fract measurable_const

private lemma abs_squareWave_le_one (x : ℝ) : |squareWave x| ≤ 1 := by
  unfold squareWave
  split_ifs <;> norm_num

private lemma measurable_partialSum (N : ℕ) : Measurable (partialSum N) := by
  unfold partialSum
  refine Finset.measurable_sum _ fun m _ => ?_
  exact measurable_const.mul (measurable_squareWave.comp (measurable_const.mul measurable_id))

private lemma measurable_diffR (N : ℕ) : Measurable (diffR N) :=
  (measurable_partialSum N).sub
    (measurable_const.mul (Real.continuous_sin.measurable.comp (measurable_const.mul measurable_id)))

private lemma bound_partialSum (N : ℕ) : ∃ C : ℝ, ∀ x : ℝ, |partialSum N x| ≤ C := by
  refine ⟨∑ m ∈ Finset.range N, |(ArithmeticFunction.moebius (2 * m + 1) : ℝ) / (2 * m + 1 : ℝ)|,
    fun x => ?_⟩
  unfold partialSum
  calc
    |∑ m ∈ Finset.range N,
        ((ArithmeticFunction.moebius (2 * m + 1) : ℝ) / (2 * m + 1 : ℝ)) *
          squareWave ((2 * m + 1 : ℝ) * x)|
      ≤ ∑ m ∈ Finset.range N,
          |((ArithmeticFunction.moebius (2 * m + 1) : ℝ) / (2 * m + 1 : ℝ)) *
            squareWave ((2 * m + 1 : ℝ) * x)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ m ∈ Finset.range N,
          |(ArithmeticFunction.moebius (2 * m + 1) : ℝ) / (2 * m + 1 : ℝ)| := by
      refine Finset.sum_le_sum fun m _ => ?_
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (abs_squareWave_le_one _)

private lemma memLp_diffC (N : ℕ) :
    MemLp (diffC N) 2 (volume.restrict (Set.Ioc (0 : ℝ) 1)) := by
  obtain ⟨C, hC⟩ := bound_partialSum N
  refine MemLp.of_bound
    (Complex.continuous_ofReal.measurable.comp (measurable_diffR N)).aestronglyMeasurable
    (C + |4 / Real.pi|) (Filter.Eventually.of_forall fun x => ?_)
  change ‖(diffR N x : ℂ)‖ ≤ C + |4 / Real.pi|
  rw [Complex.norm_real, Real.norm_eq_abs]
  unfold diffR targetFn
  calc
    |partialSum N x - (4 / Real.pi) * Real.sin (2 * Real.pi * x)|
      ≤ |partialSum N x| + |(4 / Real.pi) * Real.sin (2 * Real.pi * x)| := abs_sub _ _
    _ ≤ C + |4 / Real.pi| := by
      refine add_le_add (hC x) ?_
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)

private lemma intervalIntegrable_exp_mul_squareWave (c : ℂ) (a b : ℝ) :
    IntervalIntegrable (fun x : ℝ => Complex.exp (c * (x : ℂ)) * (squareWave x : ℂ)) volume a b := by
  have hmeas : AEStronglyMeasurable
      (fun x : ℝ => Complex.exp (c * (x : ℂ)) * (squareWave x : ℂ))
      (volume.restrict (Set.uIoc a b)) := by
    refine ((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).measurable.mul
      (Complex.continuous_ofReal.measurable.comp measurable_squareWave)).aestronglyMeasurable
  have hcont : Continuous (fun x : ℝ => ‖Complex.exp (c * (x : ℂ))‖) :=
    continuous_norm.comp (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))
  refine (hcont.intervalIntegrable a b).mono_fun' hmeas (Filter.Eventually.of_forall fun x => ?_)
  dsimp only
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_of_le_one_right (norm_nonneg _) (abs_squareWave_le_one x)

private lemma fourier_neg_one_eq (n : ℤ) (x : ℝ) :
    fourier (-n) (x : AddCircle ((1 : ℝ) - 0)) =
      Complex.exp ((-2 * Real.pi * Complex.I * (n : ℂ)) * (x : ℂ)) := by
  rw [fourier_coe_apply]
  congr 1
  push_cast
  ring

private lemma intervalIntegrable_fourier_squareWave_mul (n : ℤ) (k : ℕ) (a b : ℝ) :
    IntervalIntegrable
      (fun x : ℝ => fourier (-n) (x : AddCircle ((1 : ℝ) - 0)) • (squareWave ((k : ℝ) * x) : ℂ))
      volume a b := by
  have hmeas : AEStronglyMeasurable
      (fun x : ℝ => fourier (-n) (x : AddCircle ((1 : ℝ) - 0)) • (squareWave ((k : ℝ) * x) : ℂ))
      (volume.restrict (Set.uIoc a b)) := by
    have h1 : Measurable (fun x : ℝ => fourier (-n) (x : AddCircle ((1 : ℝ) - 0))) := by
      simp_rw [fourier_neg_one_eq]
      fun_prop
    have h2 : Measurable (fun x : ℝ => (squareWave ((k : ℝ) * x) : ℂ)) :=
      Complex.continuous_ofReal.measurable.comp
        (measurable_squareWave.comp (measurable_const.mul measurable_id))
    exact (h1.smul h2).aestronglyMeasurable
  refine (intervalIntegrable_const (c := (1 : ℝ))).mono_fun' hmeas
    (Filter.Eventually.of_forall fun x => ?_)
  dsimp only
  rw [smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have hf : ‖fourier (-n) (x : AddCircle ((1 : ℝ) - 0))‖ = 1 := by
    rw [fourier_neg_one_eq]
    have : (-2 * ↑Real.pi * Complex.I * ↑n * ↑x) =
        ((-2 * Real.pi * (n : ℝ) * x : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [this, Complex.norm_exp_ofReal_mul_I]
  rw [hf, one_mul]
  exact abs_squareWave_le_one _

private lemma fourierCoeffOn_squareWave (n : ℤ) :
    fourierCoeffOn (zero_lt_one : (0 : ℝ) < 1) (fun x : ℝ => (squareWave x : ℂ)) n =
      if Even n then 0 else 2 / (Real.pi * Complex.I * (n : ℂ)) := by
  rw [fourierCoeffOn_eq_integral]
  simp only [sub_zero, div_one, one_smul]
  have hsplit :
      ∫ x in (0 : ℝ)..1, fourier (-n) (x : AddCircle ((1 : ℝ) - 0)) • (squareWave x : ℂ) =
      (∫ x in (0 : ℝ)..(1 / 2 : ℝ),
        fourier (-n) (x : AddCircle ((1 : ℝ) - 0)) • (squareWave x : ℂ)) +
      (∫ x in (1 / 2 : ℝ)..1,
        fourier (-n) (x : AddCircle ((1 : ℝ) - 0)) • (squareWave x : ℂ)) := by
    symm
    refine intervalIntegral.integral_add_adjacent_intervals ?_ ?_
    · simpa using intervalIntegrable_fourier_squareWave_mul n 1 0 (1 / 2)
    · simpa using intervalIntegrable_fourier_squareWave_mul n 1 (1 / 2) 1
  rw [hsplit]
  have hI1 :
      ∫ x in (0 : ℝ)..(1 / 2 : ℝ),
        fourier (-n) (x : AddCircle ((1 : ℝ) - 0)) • (squareWave x : ℂ) =
      ∫ x in (0 : ℝ)..(1 / 2 : ℝ),
        Complex.exp ((-2 * Real.pi * Complex.I * (n : ℂ)) * (x : ℂ)) := by
    refine intervalIntegral.integral_congr_ae ?_
    have hne0 : ∀ᵐ x : ℝ ∂volume, x ≠ (0 : ℝ) := by
      simp [ae_iff]
    have hne12 : ∀ᵐ x : ℝ ∂volume, x ≠ (1 / 2 : ℝ) := by
      simp [ae_iff]
    filter_upwards [hne0, hne12] with x hx0 hx12 hx
    rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hx
    have hx_gt : 0 < x := hx.1
    have hx_lt : x < 1 / 2 := lt_of_le_of_ne hx.2 hx12
    have hfr : Int.fract x = x := Int.fract_eq_self.mpr ⟨le_of_lt hx_gt, by linarith⟩
    have hsw : squareWave x = 1 := by
      unfold squareWave
      rw [hfr]
      rw [if_neg (by push Not; exact ⟨ne_of_gt hx_gt, ne_of_lt hx_lt⟩), if_pos hx_lt]
    rw [smul_eq_mul, hsw, Complex.ofReal_one, mul_one, fourier_neg_one_eq]
  have hI2 :
      ∫ x in (1 / 2 : ℝ)..1,
        fourier (-n) (x : AddCircle ((1 : ℝ) - 0)) • (squareWave x : ℂ) =
      -(∫ x in (1 / 2 : ℝ)..1,
        Complex.exp ((-2 * Real.pi * Complex.I * (n : ℂ)) * (x : ℂ))) := by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr_ae ?_
    have hne1 : ∀ᵐ x : ℝ ∂volume, x ≠ (1 : ℝ) := by
      simp [ae_iff]
    filter_upwards [hne1] with x hx1 hx
    rw [Set.uIoc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1)] at hx
    have hx_gt : 1 / 2 < x := hx.1
    have hx_lt : x < 1 := lt_of_le_of_ne hx.2 hx1
    have hfr : Int.fract x = x := Int.fract_eq_self.mpr ⟨by linarith, hx_lt⟩
    have hsw : squareWave x = -1 := by
      unfold squareWave
      rw [hfr]
      rw [if_neg (by push Not; exact ⟨by linarith, ne_of_gt hx_gt⟩), if_neg (by linarith)]
    rw [smul_eq_mul, hsw, Complex.ofReal_neg, Complex.ofReal_one, mul_neg_one, fourier_neg_one_eq]
  rw [hI1, hI2]
  by_cases hn0 : n = 0
  · subst hn0
    simp
    ring
  · set c : ℂ := -2 * Real.pi * Complex.I * (n : ℂ)
    have hc : c ≠ 0 := by
      dsimp [c]
      refine mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) ?_) Complex.I_ne_zero) ?_
      · exact Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      · exact Int.cast_ne_zero.mpr hn0
    rw [integral_exp_mul_complex hc, integral_exp_mul_complex hc]
    have hexp1 : Complex.exp (c * (1 : ℝ)) = 1 := by
      have : c * (1 : ℝ) = ((-n : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
        dsimp [c]; push_cast; ring
      rw [this, Complex.exp_int_mul_two_pi_mul_I]
    have hexp0 : Complex.exp (c * (0 : ℝ)) = 1 := by simp
    rw [hexp1, hexp0]
    by_cases hev : Even n
    · rw [if_pos hev]
      obtain ⟨k, rfl⟩ := hev
      have hexp12 : Complex.exp (c * ((1 / 2 : ℝ) : ℂ)) = 1 := by
        have : c * ((1 / 2 : ℝ) : ℂ) = ((-k : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
          dsimp [c]; push_cast; ring
        rw [this, Complex.exp_int_mul_two_pi_mul_I]
      rw [hexp12]
      simp
    · rw [if_neg hev]
      obtain ⟨k, rfl⟩ := Int.not_even_iff_odd.mp hev
      have hexp12 : Complex.exp (c * ((1 / 2 : ℝ) : ℂ)) = -1 := by
        have : c * ((1 / 2 : ℝ) : ℂ) =
            -(Real.pi * Complex.I) + ((-k : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
          dsimp [c]; push_cast; ring
        rw [this, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one,
          Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one]
      rw [hexp12]
      dsimp [c]
      have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      have hI : (Complex.I : ℂ) ≠ 0 := Complex.I_ne_zero
      have hn' : ((2 * k + 1 : ℤ) : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hn0
      field_simp [hpi, hI, hn']
      ring

private lemma fourierCoeffOn_squareWave_mul (k : ℕ) (hk : 0 < k) (n : ℤ) :
    fourierCoeffOn (zero_lt_one : (0 : ℝ) < 1) (fun x : ℝ => (squareWave ((k : ℝ) * x) : ℂ)) n =
      if (k : ℤ) ∣ n then
        fourierCoeffOn (zero_lt_one : (0 : ℝ) < 1) (fun x : ℝ => (squareWave x : ℂ)) (n / k)
      else 0 := by
  rw [fourierCoeffOn_eq_integral]
  simp only [sub_zero, div_one, one_smul]
  have hkR : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hk)
  have hkC : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hk)
  have h1 :
      ∫ x in (0 : ℝ)..1,
        fourier (-n) (x : AddCircle ((1 : ℝ) - 0)) • (squareWave ((k : ℝ) * x) : ℂ) =
      ∫ x in (0 : ℝ)..1,
        Complex.exp ((-2 * Real.pi * Complex.I * (n : ℂ) / (k : ℂ)) * (((k : ℝ) * x : ℝ) : ℂ)) *
          (squareWave ((k : ℝ) * x) : ℂ) := by
    refine intervalIntegral.integral_congr fun x _ => ?_
    rw [smul_eq_mul, fourier_neg_one_eq]
    congr 2
    push_cast
    field_simp [hkC]
  rw [h1]
  set c : ℂ := -2 * Real.pi * Complex.I * (n : ℂ) / (k : ℂ)
  have hsub := intervalIntegral.integral_comp_mul_left
    (f := fun u : ℝ => Complex.exp (c * (u : ℂ)) * (squareWave u : ℂ))
    (a := (0 : ℝ)) (b := (1 : ℝ)) hkR
  rw [mul_zero, mul_one] at hsub
  rw [hsub]
  have hadj :
      ∫ u in (0 : ℝ)..(k : ℝ), Complex.exp (c * (u : ℂ)) * (squareWave u : ℂ) =
      ∑ j ∈ Finset.range k,
        ∫ u in (j : ℝ)..((j + 1 : ℕ) : ℝ), Complex.exp (c * (u : ℂ)) * (squareWave u : ℂ) := by
    symm
    have h0 := intervalIntegral.sum_integral_adjacent_intervals
      (f := fun u : ℝ => Complex.exp (c * (u : ℂ)) * (squareWave u : ℂ))
      (a := fun j : ℕ => (j : ℝ)) (n := k)
      (fun j _ => intervalIntegrable_exp_mul_squareWave c (j : ℝ) ((j + 1 : ℕ) : ℝ))
    simpa using h0
  rw [hadj]
  have hshift :
      ∀ j ∈ Finset.range k,
        ∫ u in (j : ℝ)..((j + 1 : ℕ) : ℝ), Complex.exp (c * (u : ℂ)) * (squareWave u : ℂ) =
        Complex.exp c ^ j *
          ∫ v in (0 : ℝ)..1, Complex.exp (c * (v : ℂ)) * (squareWave v : ℂ) := by
    intro j _
    have hcomp := intervalIntegral.integral_comp_add_right
      (f := fun u : ℝ => Complex.exp (c * (u : ℂ)) * (squareWave u : ℂ))
      (a := (0 : ℝ)) (b := (1 : ℝ)) (j : ℝ)
    simp only [zero_add] at hcomp
    have hcast : (1 : ℝ) + (j : ℝ) = ((j + 1 : ℕ) : ℝ) := by push_cast; ring
    rw [← hcast, ← hcomp, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun v _ => ?_
    rw [squareWave_add_nat v j, ← Complex.exp_nat_mul]
    have : c * ((v + (j : ℝ) : ℝ) : ℂ) = (j : ℂ) * c + c * (v : ℂ) := by push_cast; ring
    rw [this, Complex.exp_add, mul_assoc]
  rw [Finset.sum_congr rfl hshift, ← Finset.sum_mul]
  by_cases hdiv : (k : ℤ) ∣ n
  · rw [if_pos hdiv]
    obtain ⟨q, rfl⟩ := hdiv
    have hqk : (k : ℤ) * q / (k : ℤ) = q := Int.mul_ediv_cancel_left q (by omega)
    rw [hqk]
    have hexpc : Complex.exp c = 1 := by
      have : c = ((-q : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
        dsimp [c]; push_cast; field_simp [hkC]
      rw [this, Complex.exp_int_mul_two_pi_mul_I]
    rw [hexpc]
    simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    rw [Complex.real_smul, ← mul_assoc]
    have hcancel : (((k : ℝ)⁻¹ : ℝ) : ℂ) * (k : ℂ) = 1 := by
      push_cast; exact inv_mul_cancel₀ hkC
    rw [hcancel, one_mul, fourierCoeffOn_eq_integral]
    simp only [sub_zero, div_one, one_smul]
    refine intervalIntegral.integral_congr fun v _ => ?_
    rw [smul_eq_mul, fourier_neg_one_eq]
    congr 2
    dsimp [c]
    push_cast
    field_simp [hkC]
  · rw [if_neg hdiv]
    have hz_ne : Complex.exp c ≠ 1 := by
      intro h1'
      rw [Complex.exp_eq_one_iff] at h1'
      obtain ⟨m, hm⟩ := h1'
      have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      have h2piI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
        mul_ne_zero (mul_ne_zero (by norm_num) hpi) Complex.I_ne_zero
      have hEq : (-n : ℂ) = (m : ℂ) * (k : ℂ) := by
        have h' : (-(n : ℂ) / (k : ℂ)) * (2 * Real.pi * Complex.I) =
            (m : ℂ) * (2 * Real.pi * Complex.I) := by
          calc
            (-(n : ℂ) / (k : ℂ)) * (2 * Real.pi * Complex.I) = c := by dsimp [c]; ring
            _ = (m : ℂ) * (2 * Real.pi * Complex.I) := hm
        have h'' := mul_right_cancel₀ h2piI h'
        exact (div_eq_iff hkC).mp h''
      have hInt : (-n : ℤ) = m * (k : ℤ) := by
        exact_mod_cast hEq
      exact hdiv ⟨-m, by linarith⟩
    have hzk : Complex.exp c ^ k = 1 := by
      rw [← Complex.exp_nat_mul]
      have : (k : ℂ) * c = ((-n : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
        dsimp [c]; push_cast; field_simp [hkC]
      rw [this, Complex.exp_int_mul_two_pi_mul_I]
    rw [geom_sum_eq hz_ne, hzk, sub_self, zero_div, zero_mul, smul_zero]

private lemma fourierCoeffOn_targetFn (n : ℤ) :
    fourierCoeffOn (zero_lt_one : (0 : ℝ) < 1) (fun x : ℝ => (targetFn x : ℂ)) n =
      if n = 1 then 2 / (Real.pi * Complex.I)
      else if n = -1 then -(2 / (Real.pi * Complex.I))
      else 0 := by
  rw [fourierCoeffOn_eq_integral]
  simp only [sub_zero, div_one, one_smul]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hI : (Complex.I : ℂ) ≠ 0 := Complex.I_ne_zero
  have hrew :
      ∀ x : ℝ,
        fourier (-n) (x : AddCircle ((1 : ℝ) - 0)) • (targetFn x : ℂ) =
        (2 / (Real.pi * Complex.I)) *
          Complex.exp ((2 * Real.pi * Complex.I * ((1 - n : ℤ) : ℂ)) * (x : ℂ)) -
        (2 / (Real.pi * Complex.I)) *
          Complex.exp ((2 * Real.pi * Complex.I * ((-1 - n : ℤ) : ℂ)) * (x : ℂ)) := by
    intro x
    rw [smul_eq_mul, fourier_neg_one_eq]
    unfold targetFn
    rw [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_ofNat, Complex.ofReal_sin]
    rw [Complex.sin]
    have h1 :
        Complex.exp ((-2 * Real.pi * Complex.I * (n : ℂ)) * (x : ℂ)) *
          Complex.exp ((2 * Real.pi * x : ℝ) * Complex.I) =
        Complex.exp ((2 * Real.pi * Complex.I * ((1 - n : ℤ) : ℂ)) * (x : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    have h2 :
        Complex.exp ((-2 * Real.pi * Complex.I * (n : ℂ)) * (x : ℂ)) *
          Complex.exp (-(2 * Real.pi * x : ℝ) * Complex.I) =
        Complex.exp ((2 * Real.pi * Complex.I * ((-1 - n : ℤ) : ℂ)) * (x : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    have halg : ∀ a b c : ℂ,
        a * ((4 / (Real.pi : ℂ)) * ((c - b) * Complex.I / 2)) =
        (2 / ((Real.pi : ℂ) * Complex.I)) * (a * b) -
        (2 / ((Real.pi : ℂ) * Complex.I)) * (a * c) := by
      intro a b c
      field_simp [hpi, hI]
      rw [Complex.I_sq]
      ring
    calc
      Complex.exp ((-2 * Real.pi * Complex.I * (n : ℂ)) * (x : ℂ)) *
          ((4 / (Real.pi : ℂ)) *
            ((Complex.exp (-((2 * Real.pi * x : ℝ) : ℂ) * Complex.I) -
              Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I)) * Complex.I / 2))
        = (2 / ((Real.pi : ℂ) * Complex.I)) *
            (Complex.exp ((-2 * Real.pi * Complex.I * (n : ℂ)) * (x : ℂ)) *
              Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I)) -
          (2 / ((Real.pi : ℂ) * Complex.I)) *
            (Complex.exp ((-2 * Real.pi * Complex.I * (n : ℂ)) * (x : ℂ)) *
              Complex.exp (-((2 * Real.pi * x : ℝ) : ℂ) * Complex.I)) := halg _ _ _
      _ = _ := by rw [h1, h2]
  rw [intervalIntegral.integral_congr fun x _ => hrew x]
  have hint : ∀ m : ℤ,
      ∫ x in (0 : ℝ)..1,
        Complex.exp ((2 * Real.pi * Complex.I * (m : ℂ)) * (x : ℂ)) =
      if m = 0 then 1 else 0 := by
    intro m
    by_cases hm : m = 0
    · subst hm; simp
    · rw [if_neg hm]
      have hc : (2 * Real.pi * Complex.I * (m : ℂ)) ≠ 0 :=
        mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hpi) hI) (Int.cast_ne_zero.mpr hm)
      rw [integral_exp_mul_complex hc]
      have h1 : Complex.exp ((2 * Real.pi * Complex.I * (m : ℂ)) * (1 : ℝ)) = 1 := by
        have : (2 * Real.pi * Complex.I * (m : ℂ)) * (1 : ℝ) =
            (m : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; ring
        rw [this, Complex.exp_int_mul_two_pi_mul_I]
      rw [h1]
      simp
  have hcont : ∀ m : ℤ,
      IntervalIntegrable
        (fun x : ℝ => (2 / (Real.pi * Complex.I)) *
          Complex.exp ((2 * Real.pi * Complex.I * (m : ℂ)) * (x : ℂ)))
        volume 0 1 := fun m =>
    (continuous_const.mul
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))).intervalIntegrable 0 1
  rw [intervalIntegral.integral_sub (hcont (1 - n)) (hcont (-1 - n)),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    hint (1 - n), hint (-1 - n)]
  by_cases h1 : n = 1
  · subst h1; simp
  · by_cases hm1 : n = -1
    · subst hm1; simp
    · have h1' : (1 : ℤ) - n ≠ 0 := by omega
      have hm1' : (-1 : ℤ) - n ≠ 0 := by omega
      simp [h1, hm1, h1', hm1']

private lemma sum_moebius_divisors (m : ℕ) (hm : 0 < m) :
    ∑ d ∈ m.divisors, (ArithmeticFunction.moebius d : ℤ) = if m = 1 then 1 else 0 := by
  have h := congr_arg (fun f : ArithmeticFunction ℤ => f m) ArithmeticFunction.moebius_mul_coe_zeta
  rw [ArithmeticFunction.mul_apply, ArithmeticFunction.one_apply] at h
  have hsum :
      ∑ x ∈ m.divisorsAntidiagonal,
        (ArithmeticFunction.moebius x.1 : ℤ) * (ArithmeticFunction.zeta : ArithmeticFunction ℤ) x.2 =
      ∑ d ∈ m.divisors, (ArithmeticFunction.moebius d : ℤ) := by
    rw [Nat.sum_divisorsAntidiagonal (fun d e =>
      (ArithmeticFunction.moebius d : ℤ) * (ArithmeticFunction.zeta : ArithmeticFunction ℤ) e)]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hne : m / d ≠ 0 := by
      have hd_le : d ≤ m := Nat.le_of_dvd hm (Nat.dvd_of_mem_divisors hd)
      have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd
      exact Nat.div_ne_zero_iff.mpr ⟨ne_of_gt hd_pos, hd_le⟩
    simp [ArithmeticFunction.zeta_apply, hne]
  rw [← hsum]
  exact h

private lemma fourierCoeffOn_partialSum (N : ℕ) (n : ℤ) :
    fourierCoeffOn (zero_lt_one : (0 : ℝ) < 1) (fun x : ℝ => (partialSum N x : ℂ)) n =
      if Even n then 0
      else
        (2 / (Real.pi * Complex.I * (n : ℂ))) *
          ∑ d ∈ n.natAbs.divisors with d ≤ 2 * N - 1, (ArithmeticFunction.moebius d : ℂ) := by
  rw [fourierCoeffOn_eq_integral]
  simp only [sub_zero, div_one, one_smul]
  have hsum_int :
      ∫ x in (0 : ℝ)..1,
        fourier (-n) (x : AddCircle ((1 : ℝ) - 0)) • (partialSum N x : ℂ) =
      ∑ m ∈ Finset.range N,
        ((ArithmeticFunction.moebius (2 * m + 1) : ℂ) / (2 * m + 1 : ℂ)) *
          fourierCoeffOn (zero_lt_one : (0 : ℝ) < 1)
            (fun x : ℝ => (squareWave (((2 * m + 1 : ℕ) : ℝ) * x) : ℂ)) n := by
    have hpoint :
        ∀ x : ℝ,
          fourier (-n) (x : AddCircle ((1 : ℝ) - 0)) • (partialSum N x : ℂ) =
          ∑ m ∈ Finset.range N,
            ((ArithmeticFunction.moebius (2 * m + 1) : ℂ) / (2 * m + 1 : ℂ)) *
              (fourier (-n) (x : AddCircle ((1 : ℝ) - 0)) •
                (squareWave (((2 * m + 1 : ℕ) : ℝ) * x) : ℂ)) := by
      intro x
      unfold partialSum
      rw [Complex.ofReal_sum, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_intCast]
      push_cast
      rw [smul_eq_mul]
      ring
    rw [intervalIntegral.integral_congr fun x _ => hpoint x]
    rw [intervalIntegral.integral_finsetSum]
    · refine Finset.sum_congr rfl fun m _ => ?_
      rw [intervalIntegral.integral_const_mul, fourierCoeffOn_eq_integral]
      simp only [sub_zero, div_one, one_smul]
    · intro m _
      exact (intervalIntegrable_fourier_squareWave_mul n (2 * m + 1) 0 1).const_mul _
  rw [hsum_int]
  by_cases hev : Even n
  · rw [if_pos hev]
    refine Finset.sum_eq_zero fun m _ => ?_
    rw [fourierCoeffOn_squareWave_mul (2 * m + 1) (by omega) n]
    split_ifs with hdiv
    · rw [fourierCoeffOn_squareWave]
      have hq_even : Even (n / ((2 * m + 1 : ℕ) : ℤ)) := by
        obtain ⟨r, hr⟩ := hev
        obtain ⟨q, hq⟩ := hdiv
        have hq' : n / ((2 * m + 1 : ℕ) : ℤ) = q := by
          rw [hq]; exact Int.mul_ediv_cancel_left q (by omega)
        rw [hq']
        have h2 : (2 : ℤ) ∣ ((2 * m + 1 : ℕ) : ℤ) * q := by
          refine ⟨r, ?_⟩; linarith
        have hcop : IsCoprime (2 : ℤ) ((2 * m + 1 : ℕ) : ℤ) := by
          refine ⟨-(m : ℤ), 1, ?_⟩; push_cast; ring
        obtain ⟨t, ht⟩ := hcop.dvd_of_dvd_mul_left h2
        exact ⟨t, by linarith⟩
      rw [if_pos hq_even, mul_zero]
    · rw [mul_zero]
  · rw [if_neg hev]
    have hodd : Odd n := Int.not_even_iff_odd.mp hev
    have hn0 : n ≠ 0 := by
      rintro rfl; exact hev Even.zero
    have hterm :
        ∀ m ∈ Finset.range N,
          ((ArithmeticFunction.moebius (2 * m + 1) : ℂ) / (2 * m + 1 : ℂ)) *
            fourierCoeffOn (zero_lt_one : (0 : ℝ) < 1)
              (fun x : ℝ => (squareWave (((2 * m + 1 : ℕ) : ℝ) * x) : ℂ)) n =
          if ((2 * m + 1 : ℕ) : ℤ) ∣ n then
            (2 / (Real.pi * Complex.I * (n : ℂ))) * (ArithmeticFunction.moebius (2 * m + 1) : ℂ)
          else 0 := by
      intro m _
      rw [fourierCoeffOn_squareWave_mul (2 * m + 1) (by omega) n]
      split_ifs with hdiv
      · rw [fourierCoeffOn_squareWave]
        have hq_odd : Odd (n / ((2 * m + 1 : ℕ) : ℤ)) := by
          obtain ⟨q, hq⟩ := hdiv
          have hq' : n / ((2 * m + 1 : ℕ) : ℤ) = q := by
            rw [hq]; exact Int.mul_ediv_cancel_left q (by omega)
          rw [hq']
          by_contra hnot
          have hqev : Even q := Int.not_odd_iff_even.mp hnot
          exact hev (hq ▸ hqev.mul_left _)
        rw [if_neg (Int.not_even_iff_odd.mpr hq_odd)]
        obtain ⟨q, hq⟩ := hdiv
        have hq' : n / ((2 * m + 1 : ℕ) : ℤ) = q := by
          rw [hq]; exact Int.mul_ediv_cancel_left q (by omega)
        rw [hq']
        have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
        have hI : (Complex.I : ℂ) ≠ 0 := Complex.I_ne_zero
        have h2m1 : ((2 * m + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hq0 : (q : ℂ) ≠ 0 := by
          intro hq0'
          have : q = 0 := Int.cast_eq_zero.mp hq0'
          subst this
          exact hn0 (by simp [hq])
        have hn_eq : (n : ℂ) = ((2 * m + 1 : ℕ) : ℂ) * (q : ℂ) := by
          exact_mod_cast hq
        rw [hn_eq]
        push_cast
        field_simp [hpi, hI, h2m1, hq0]
      · rw [mul_zero]
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter, ← Finset.mul_sum]
    congr 1
    refine Finset.sum_bij (fun m _ => 2 * m + 1) ?_ ?_ ?_ ?_
    · intro m hm
      rw [Finset.mem_filter] at hm ⊢
      rw [Finset.mem_range] at hm
      refine ⟨Nat.mem_divisors.mpr ⟨Int.ofNat_dvd_left.mp hm.2, Int.natAbs_ne_zero.mpr hn0⟩, ?_⟩
      omega
    · intro m1 _ m2 _ h; omega
    · intro d hd
      rw [Finset.mem_filter] at hd
      have hd_dvd : d ∣ n.natAbs := Nat.dvd_of_mem_divisors hd.1
      have hd_odd : Odd d := by
        have hnat_odd : Odd n.natAbs := by
          obtain ⟨r, rfl⟩ := hodd
          have : (2 * r + 1).natAbs % 2 = 1 := by omega
          exact Nat.odd_iff.mpr this
        exact hnat_odd.of_dvd_nat hd_dvd
      obtain ⟨m, rfl⟩ := hd_odd
      refine ⟨m, ?_, rfl⟩
      rw [Finset.mem_filter, Finset.mem_range]
      exact ⟨by omega, Int.ofNat_dvd_left.mpr hd_dvd⟩
    · intro m _; rfl

private lemma fourierCoeffOn_diffC_eq (N : ℕ) (n : ℤ) :
    fourierCoeffOn (zero_lt_one : (0 : ℝ) < 1) (diffC N) n =
      fourierCoeffOn (zero_lt_one : (0 : ℝ) < 1) (fun x : ℝ => (partialSum N x : ℂ)) n -
      fourierCoeffOn (zero_lt_one : (0 : ℝ) < 1) (fun x : ℝ => (targetFn x : ℂ)) n := by
  rw [fourierCoeffOn_eq_integral, fourierCoeffOn_eq_integral, fourierCoeffOn_eq_integral]
  simp only [sub_zero, div_one, one_smul]
  have hint1 : IntervalIntegrable
      (fun x : ℝ => fourier (-n) (x : AddCircle ((1 : ℝ) - 0)) • (partialSum N x : ℂ))
      volume 0 1 := by
    have hpoint :
        (fun x : ℝ => fourier (-n) (x : AddCircle ((1 : ℝ) - 0)) • (partialSum N x : ℂ)) =
        (∑ m ∈ Finset.range N, fun x : ℝ =>
          ((ArithmeticFunction.moebius (2 * m + 1) : ℂ) / (2 * m + 1 : ℂ)) *
            (fourier (-n) (x : AddCircle ((1 : ℝ) - 0)) •
              (squareWave (((2 * m + 1 : ℕ) : ℝ) * x) : ℂ))) := by
      ext x
      rw [Finset.sum_apply]
      unfold partialSum
      rw [Complex.ofReal_sum, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_intCast]
      push_cast; rw [smul_eq_mul]; ring
    rw [hpoint]
    exact IntervalIntegrable.sum _ fun m _ =>
      (intervalIntegrable_fourier_squareWave_mul n (2 * m + 1) 0 1).const_mul _
  have hint2 : IntervalIntegrable
      (fun x : ℝ => fourier (-n) (x : AddCircle ((1 : ℝ) - 0)) • (targetFn x : ℂ))
      volume 0 1 := by
    have hcont : Continuous
        (fun x : ℝ => fourier (-n) (x : AddCircle ((1 : ℝ) - 0)) • (targetFn x : ℂ)) := by
      have h1 : Continuous (fun x : ℝ => fourier (-n) (x : AddCircle ((1 : ℝ) - 0))) := by
        simp_rw [fourier_neg_one_eq]; fun_prop
      have h2 : Continuous (fun x : ℝ => (targetFn x : ℂ)) := by
        unfold targetFn; fun_prop
      exact h1.smul h2
    exact hcont.intervalIntegrable 0 1
  rw [← intervalIntegral.integral_sub hint1 hint2]
  refine intervalIntegral.integral_congr fun x _ => ?_
  unfold diffC diffR
  rw [Complex.ofReal_sub, smul_sub]

private lemma fourierCoeffOn_diffC_eq_zero_of_le (N : ℕ) (_hN : 1 ≤ N) (n : ℤ)
    (hle : n.natAbs ≤ 2 * N - 1) :
    fourierCoeffOn (zero_lt_one : (0 : ℝ) < 1) (diffC N) n = 0 := by
  rw [fourierCoeffOn_diffC_eq, fourierCoeffOn_partialSum, fourierCoeffOn_targetFn]
  by_cases hev : Even n
  · have h1 : n ≠ 1 := by rintro rfl; exact (by decide : ¬Even (1 : ℤ)) hev
    have hm1 : n ≠ -1 := by rintro rfl; exact (by decide : ¬Even (-1 : ℤ)) hev
    simp [hev, h1, hm1]
  · rw [if_neg hev]
    have hn0 : n ≠ 0 := by rintro rfl; exact hev Even.zero
    have hfilt :
        n.natAbs.divisors.filter (fun d => d ≤ 2 * N - 1) = n.natAbs.divisors := by
      refine Finset.filter_true_of_mem fun d hd => ?_
      exact le_trans (Nat.le_of_dvd (Int.natAbs_pos.mpr hn0) (Nat.dvd_of_mem_divisors hd)) hle
    rw [hfilt]
    have hsum :
        ∑ d ∈ n.natAbs.divisors, (ArithmeticFunction.moebius d : ℂ) =
        if n.natAbs = 1 then 1 else 0 := by
      have hZ := sum_moebius_divisors n.natAbs (Int.natAbs_pos.mpr hn0)
      have hC := congr_arg (Int.cast (R := ℂ)) hZ
      push_cast at hC
      split_ifs at hC ⊢ <;> simpa using hC
    rw [hsum]
    by_cases h1 : n = 1
    · subst h1; simp
    · by_cases hm1 : n = -1
      · subst hm1; simp [div_neg]
      · have hne1 : n.natAbs ≠ 1 := by omega
        simp [h1, hm1, hne1]

private lemma card_squarefree_divisors_le (m : ℕ) (hm : 0 < m) :
    (m.divisors.filter Squarefree).card ≤ 2 ^ m.primeFactors.card := by
  have hinj :
      Set.InjOn (fun d : ℕ => d.primeFactors) (m.divisors.filter Squarefree : Set ℕ) := by
    intro d1 hd1 d2 hd2 heq
    simp only [Finset.mem_coe, Finset.mem_filter] at hd1 hd2
    have h1 := Nat.prod_primeFactors_of_squarefree hd1.2
    have h2 := Nat.prod_primeFactors_of_squarefree hd2.2
    dsimp only at heq
    rw [← h1, ← h2, heq]
  have hmaps :
      Set.MapsTo (fun d : ℕ => d.primeFactors)
        (m.divisors.filter Squarefree : Set ℕ) (m.primeFactors.powerset : Set (Finset ℕ)) := by
    intro d hd
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_powerset] at hd ⊢
    exact Nat.primeFactors_mono (Nat.dvd_of_mem_divisors hd.1) (ne_of_gt hm)
  calc
    (m.divisors.filter Squarefree).card
      ≤ m.primeFactors.powerset.card := Finset.card_le_card_of_injOn _ hmaps hinj
    _ = 2 ^ m.primeFactors.card := Finset.card_powerset _

private lemma four_pow_primeFactors_le (m : ℕ) (hm : 0 < m) :
    (4 ^ m.primeFactors.card : ℝ) ≤ (16 ^ 8 : ℝ) * Real.sqrt (m : ℝ) := by
  have hnat : 16 ^ m.primeFactors.card ≤ 16 ^ 16 * m := by
    let S := m.primeFactors
    let S1 := S.filter (· < 16)
    let S2 := S.filter (fun p => ¬p < 16)
    have hcard : S.card = S1.card + S2.card := by
      have hunion : S1 ∪ S2 = S := Finset.filter_union_filter_not_eq (· < 16) S
      have hdisj : Disjoint S1 S2 := Finset.disjoint_filter_filter_not S S (· < 16)
      rw [← hunion, Finset.card_union_of_disjoint hdisj]
    have hS1 : S1.card ≤ 16 := by
      calc
        S1.card ≤ (Finset.range 16).card := Finset.card_le_card fun p hp => by
          rw [Finset.mem_filter] at hp
          exact Finset.mem_range.mpr hp.2
        _ = 16 := Finset.card_range 16
    have hS2 : 16 ^ S2.card ≤ m := by
      calc
        16 ^ S2.card = ∏ _p ∈ S2, 16 := by simp
        _ ≤ ∏ p ∈ S2, p := Finset.prod_le_prod' fun p hp => by
          rw [Finset.mem_filter] at hp; omega
        _ ≤ ∏ p ∈ S, p := Finset.prod_le_prod_of_subset_of_one_le'
          (Finset.filter_subset _ _) (fun p hp _ => (Nat.prime_of_mem_primeFactors hp).one_lt.le)
        _ ≤ m := Nat.le_of_dvd hm (Nat.prod_primeFactors_dvd m)
    rw [hcard, pow_add]
    exact Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) hS1) hS2
  have hreal : ((4 ^ m.primeFactors.card : ℝ) ^ 2) ≤ ((16 ^ 8 : ℝ) * Real.sqrt (m : ℝ)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg m)]
    have h1 : ((4 ^ m.primeFactors.card : ℝ) ^ 2) = ((16 ^ m.primeFactors.card : ℕ) : ℝ) := by
      push_cast
      rw [← pow_mul, mul_comm, pow_mul]
      norm_num
    have h2 : (16 ^ 8 : ℝ) ^ 2 * (m : ℝ) = ((16 ^ 16 * m : ℕ) : ℝ) := by
      push_cast; ring
    rw [h1, h2]
    exact_mod_cast hnat
  nlinarith [sq_nonneg ((16 ^ 8 : ℝ) * Real.sqrt (m : ℝ) - (4 ^ m.primeFactors.card : ℝ)),
    show (0 : ℝ) ≤ (4 ^ m.primeFactors.card : ℝ) by positivity,
    show (0 : ℝ) ≤ (16 ^ 8 : ℝ) * Real.sqrt (m : ℝ) by positivity]

private lemma norm_fourierCoeffOn_diffC_sq_le (N : ℕ) (hN : 1 ≤ N) (n : ℤ) :
    ‖fourierCoeffOn (zero_lt_one : (0 : ℝ) < 1) (diffC N) n‖ ^ 2 ≤
      (4 * (16 ^ 8 : ℝ) / Real.pi ^ 2) * |(n : ℝ)| ^ (-(3 / 2 : ℝ)) := by
  by_cases hle : n.natAbs ≤ 2 * N - 1
  · rw [fourierCoeffOn_diffC_eq_zero_of_le N hN n hle, norm_zero, zero_pow two_ne_zero]
    positivity
  · have hgt : 2 * N - 1 < n.natAbs := not_le.mp hle
    have hgt1 : 1 < n.natAbs := by omega
    have hn0 : n ≠ 0 := by omega
    have h1 : n ≠ 1 := by omega
    have hm1 : n ≠ -1 := by omega
    rw [fourierCoeffOn_diffC_eq, fourierCoeffOn_targetFn, if_neg h1, if_neg hm1, sub_zero,
      fourierCoeffOn_partialSum]
    by_cases hev : Even n
    · rw [if_pos hev, norm_zero, zero_pow two_ne_zero]
      positivity
    · rw [if_neg hev, norm_mul, mul_pow]
      have hnorm1 : ‖(2 : ℂ) / (Real.pi * Complex.I * (n : ℂ))‖ ^ 2 =
          4 / (Real.pi ^ 2 * (n.natAbs : ℝ) ^ 2) := by
        rw [norm_div, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
          Real.norm_eq_abs, abs_of_pos Real.pi_pos, Complex.norm_I, mul_one,
          Complex.norm_intCast, div_pow, mul_pow]
        have habs : |(n : ℝ)| = (n.natAbs : ℝ) := by
          rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
        rw [habs]
        norm_num
      rw [hnorm1]
      have hsum_le :
          ‖∑ d ∈ n.natAbs.divisors with d ≤ 2 * N - 1, (ArithmeticFunction.moebius d : ℂ)‖ ≤
          (2 ^ n.natAbs.primeFactors.card : ℝ) := by
        calc
          ‖∑ d ∈ n.natAbs.divisors with d ≤ 2 * N - 1, (ArithmeticFunction.moebius d : ℂ)‖
            ≤ ∑ d ∈ n.natAbs.divisors with d ≤ 2 * N - 1, ‖(ArithmeticFunction.moebius d : ℂ)‖ :=
              norm_sum_le _ _
          _ ≤ ∑ d ∈ n.natAbs.divisors.filter Squarefree, (1 : ℝ) := by
              rw [← Finset.sum_filter_of_ne (p := Squarefree)]
              · refine (Finset.sum_le_sum fun d _ => ?_).trans
                  (Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => zero_le_one))
                · rcases ArithmeticFunction.moebius_eq_or d with h | h | h <;>
                    simp [h]
                · intro d hd
                  rw [Finset.mem_filter] at hd ⊢
                  exact ⟨(Finset.mem_filter.mp hd.1).1, hd.2⟩
              · intro d _ hne
                rw [norm_ne_zero_iff, Int.cast_ne_zero] at hne
                exact ArithmeticFunction.moebius_ne_zero_iff_squarefree.mp hne
          _ = ((n.natAbs.divisors.filter Squarefree).card : ℝ) := by simp
          _ ≤ (2 ^ n.natAbs.primeFactors.card : ℝ) := by
              exact_mod_cast card_squarefree_divisors_le n.natAbs (by omega)
      have hsum_sq :
          ‖∑ d ∈ n.natAbs.divisors with d ≤ 2 * N - 1, (ArithmeticFunction.moebius d : ℂ)‖ ^ 2 ≤
          (4 ^ n.natAbs.primeFactors.card : ℝ) := by
        calc
          ‖∑ d ∈ n.natAbs.divisors with d ≤ 2 * N - 1, (ArithmeticFunction.moebius d : ℂ)‖ ^ 2
            ≤ (2 ^ n.natAbs.primeFactors.card : ℝ) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) hsum_le 2
          _ = (4 ^ n.natAbs.primeFactors.card : ℝ) := by
              rw [← pow_mul, mul_comm, pow_mul]; norm_num
      have hfour := four_pow_primeFactors_le n.natAbs (by omega)
      have hm_pos : (0 : ℝ) < (n.natAbs : ℝ) := Nat.cast_pos.mpr (by omega)
      have habs : |(n : ℝ)| = (n.natAbs : ℝ) := by
        rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
      rw [habs]
      have hrpow :
          Real.sqrt (n.natAbs : ℝ) / (n.natAbs : ℝ) ^ 2 = (n.natAbs : ℝ) ^ (-(3 / 2 : ℝ)) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (n.natAbs : ℝ) 2,
          ← Real.rpow_sub hm_pos]
        norm_num
      calc
        4 / (Real.pi ^ 2 * (n.natAbs : ℝ) ^ 2) *
            ‖∑ d ∈ n.natAbs.divisors with d ≤ 2 * N - 1, (ArithmeticFunction.moebius d : ℂ)‖ ^ 2
          ≤ 4 / (Real.pi ^ 2 * (n.natAbs : ℝ) ^ 2) *
              ((16 ^ 8 : ℝ) * Real.sqrt (n.natAbs : ℝ)) := by
            gcongr
            exact hsum_sq.trans hfour
        _ = (4 * (16 ^ 8 : ℝ) / Real.pi ^ 2) * (Real.sqrt (n.natAbs : ℝ) / (n.natAbs : ℝ) ^ 2) := by
            ring
        _ = (4 * (16 ^ 8 : ℝ) / Real.pi ^ 2) * (n.natAbs : ℝ) ^ (-(3 / 2 : ℝ)) := by
            rw [hrpow]

private lemma tendsto_integral_diffR_sq :
    Tendsto (fun N : ℕ => ∫ x in (0 : ℝ)..1, ‖diffC N x‖ ^ 2) atTop (𝓝 0) := by
  have hparseval :
      ∀ N : ℕ,
        ∫ x in (0 : ℝ)..1, ‖diffC N x‖ ^ 2 =
        ∑' n : ℤ, ‖fourierCoeffOn (zero_lt_one : (0 : ℝ) < 1) (diffC N) n‖ ^ 2 := by
    intro N
    have h := tsum_sq_fourierCoeffOn (zero_lt_one : (0 : ℝ) < 1) (memLp_diffC N)
    simp only [sub_zero, inv_one, one_smul] at h
    exact h.symm
  simp_rw [hparseval]
  have hsum : Summable (fun n : ℤ => (4 * (16 ^ 8 : ℝ) / Real.pi ^ 2) * |(n : ℝ)| ^ (-(3 / 2 : ℝ))) :=
    (Real.summable_abs_int_rpow (by norm_num : (1 : ℝ) < 3 / 2)).mul_left _
  have hpt :
      ∀ n : ℤ,
        Tendsto (fun N : ℕ => ‖fourierCoeffOn (zero_lt_one : (0 : ℝ) < 1) (diffC N) n‖ ^ 2)
          atTop (𝓝 0) := by
    intro n
    refine tendsto_atTop_of_eventually_const (i₀ := n.natAbs + 1) fun N hN => ?_
    rw [fourierCoeffOn_diffC_eq_zero_of_le N (by omega) n (by omega), norm_zero,
      zero_pow two_ne_zero]
  have hdom :
      ∀ᶠ N in atTop, ∀ n : ℤ,
        ‖‖fourierCoeffOn (zero_lt_one : (0 : ℝ) < 1) (diffC N) n‖ ^ 2‖ ≤
          (4 * (16 ^ 8 : ℝ) / Real.pi ^ 2) * |(n : ℝ)| ^ (-(3 / 2 : ℝ)) := by
    filter_upwards [Filter.eventually_ge_atTop 1] with N hN n
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact norm_fourierCoeffOn_diffC_sq_le N hN n
  simpa using tendsto_tsum_of_dominated_convergence hsum hpt hdom

theorem OMA.solution : type_of% @OMA.S_mo_353785.main := by
  have heq :
      ∀ N : ℕ,
        eLpNorm (fun x : ℝ => partialSum N x - (4 / Real.pi) * Real.sin (2 * Real.pi * x)) 2
          (volume.restrict (Set.Ioc (0 : ℝ) 1)) =
        (ENNReal.ofReal (∫ x in (0 : ℝ)..1, ‖diffC N x‖ ^ 2)) ^ ((1 : ℝ) / 2) := by
    intro N
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
    simp only [ENNReal.toReal_ofNat]
    congr 1
    have hnorm :
        ∀ x : ℝ,
          ‖partialSum N x - (4 / Real.pi) * Real.sin (2 * Real.pi * x)‖ₑ ^ (2 : ℝ) =
          ENNReal.ofReal (‖diffC N x‖ ^ 2) := by
      intro x
      have hd : partialSum N x - (4 / Real.pi) * Real.sin (2 * Real.pi * x) = diffR N x := rfl
      rw [hd]
      have h1 : ‖diffC N x‖ = ‖diffR N x‖ := by
        unfold diffC; exact Complex.norm_real _
      rw [h1, ← ofReal_norm, ENNReal.rpow_two, ← ENNReal.ofReal_pow (norm_nonneg _) 2]
    simp_rw [hnorm]
    have hint : Integrable (fun x : ℝ => ‖diffC N x‖ ^ 2) (volume.restrict (Set.Ioc (0 : ℝ) 1)) :=
      (memLp_two_iff_integrable_sq_norm (memLp_diffC N).aestronglyMeasurable).mp (memLp_diffC N)
    rw [← ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall fun x => sq_nonneg _)]
    rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  simp_rw [heq]
  have h1 :
      Tendsto (fun N : ℕ => ENNReal.ofReal (∫ x in (0 : ℝ)..1, ‖diffC N x‖ ^ 2)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.ofReal_zero] using
      (ENNReal.continuous_ofReal.tendsto 0).comp tendsto_integral_diffR_sq
  have h2 :
      Tendsto (fun y : ENNReal => y ^ ((1 : ℝ) / 2)) (𝓝 0) (𝓝 0) := by
    simpa only [ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] using
      (ENNReal.continuous_rpow_const (y := (1 : ℝ) / 2)).tendsto 0
  exact h2.comp h1
