import OMAStatements.S_mo_242734

/-!
Proof of Symmetry of function defined by integral (MathOverflow 242734)

We prove that for all alpha, beta in (-1, 1):
1. f(alpha, beta) = f(beta, alpha), and
2. for alpha != 0 and beta != 0,
   f(alpha, beta) = pi * sin(pi * alpha * beta) / (sin(pi * alpha) * sin(pi * beta)).

Proof outline:
- Establish positivity of the denominator and integrability on (0, 1] and (1, infty).
- Split the integral at 1 and apply y = x^-1 on (1, infty) to express f(alpha, beta)
  as an integral over (0, 1).
- Evaluate f(0, beta) = pi * beta / sin(pi * beta) directly via arctan.
- Expand sin(pi * beta) / (1 + 2 * x * cos(pi * beta) + x^2) as a geometric series on (0, 1),
  and integrate term-by-term against (x^alpha + x^(-alpha) - 2) using absolute summability
  (terms decay as O(n^-3)).
- Identify the resulting sine series with the Fourier series of the continuous 2-periodic
  function G(t) = pi * sin(pi * alpha * t) / sin(pi * alpha) - pi * t on [-1, 1].
- Deduce f(alpha, 0) = f(0, alpha) by dominated convergence along beta_n = 1 / (n + 2) -> 0.
-/

namespace OMA.S_mo_242734

open MeasureTheory Filter Set

section Helpers

private noncomputable def denom (β x : ℝ) : ℝ :=
  1 + 2 * x * Real.cos (Real.pi * β) + x ^ 2

private noncomputable def integrand (α β x : ℝ) : ℝ :=
  x ^ α / denom β x

private lemma neg_one_lt_cos_pi_mul {β : ℝ} (hβ : β ∈ Set.Ioo (-1 : ℝ) 1) :
    -1 < Real.cos (Real.pi * β) := by
  rcases le_total 0 β with hβ0 | hβ0
  · have hlt : Real.cos Real.pi < Real.cos (Real.pi * β) :=
      Real.cos_lt_cos_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le hβ0) le_rfl
        (by nlinarith [Real.pi_pos, hβ.2])
    rwa [Real.cos_pi] at hlt
  · have hlt : Real.cos Real.pi < Real.cos (Real.pi * (-β)) :=
      Real.cos_lt_cos_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le (by linarith)) le_rfl
        (by nlinarith [Real.pi_pos, hβ.1])
    rw [mul_neg, Real.cos_neg, Real.cos_pi] at hlt
    exact hlt

private lemma sin_pi_mul_pos {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    0 < Real.sin (Real.pi * t) :=
  Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos ht.1) (by nlinarith [Real.pi_pos, ht.2])

private lemma sin_pi_mul_ne_zero {t : ℝ} (ht : t ∈ Set.Ioo (-1 : ℝ) 1) (ht0 : t ≠ 0) :
    Real.sin (Real.pi * t) ≠ 0 := by
  rcases lt_or_gt_of_ne ht0 with h | h
  · have hpos : 0 < Real.sin (Real.pi * (-t)) :=
      sin_pi_mul_pos ⟨by linarith, by linarith [ht.1]⟩
    rw [mul_neg, Real.sin_neg] at hpos
    linarith
  · exact (sin_pi_mul_pos ⟨h, ht.2⟩).ne'

private lemma denom_ge_delta_mul {β x : ℝ} (hβ : β ∈ Set.Ioo (-1 : ℝ) 1) (hx : 0 ≤ x) :
    min 1 (1 + Real.cos (Real.pi * β)) * (1 + x ^ 2) ≤ denom β x := by
  dsimp only [denom]
  rcases le_or_gt 0 (Real.cos (Real.pi * β)) with hc | hc
  · have hmin : min 1 (1 + Real.cos (Real.pi * β)) ≤ 1 := min_le_left _ _
    nlinarith [sq_nonneg x]
  · have hmin : min 1 (1 + Real.cos (Real.pi * β)) ≤ 1 + Real.cos (Real.pi * β) := min_le_right _ _
    nlinarith [sq_nonneg (x - 1), sq_nonneg x]

private lemma denom_pos {β x : ℝ} (hβ : β ∈ Set.Ioo (-1 : ℝ) 1) (hx : 0 ≤ x) :
    0 < denom β x := by
  have hδ : 0 < min 1 (1 + Real.cos (Real.pi * β)) :=
    lt_min zero_lt_one (by linarith [neg_one_lt_cos_pi_mul hβ])
  have h1 : 0 < 1 + x ^ 2 := by positivity
  exact lt_of_lt_of_le (mul_pos hδ h1) (denom_ge_delta_mul hβ hx)

private lemma continuousOn_integrand {α β : ℝ} (hβ : β ∈ Set.Ioo (-1 : ℝ) 1) :
    ContinuousOn (integrand α β) (Set.Ioi (0 : ℝ)) := by
  refine ContinuousOn.div ?_ ?_ ?_
  · exact continuousOn_id.rpow_const fun x hx ↦ Or.inl (Set.mem_Ioi.mp hx).ne'
  · exact ((continuous_const.add ((continuous_const.mul continuous_id).mul continuous_const)).add
      (continuous_pow 2)).continuousOn
  · intro x hx
    exact (denom_pos hβ (Set.mem_Ioi.mp hx).le).ne'

private lemma integrableOn_integrand_Ioc {α β : ℝ} (hα : α ∈ Set.Ioo (-1 : ℝ) 1)
    (hβ : β ∈ Set.Ioo (-1 : ℝ) 1) :
    IntegrableOn (integrand α β) (Set.Ioc (0 : ℝ) 1) := by
  set δ := min 1 (1 + Real.cos (Real.pi * β))
  have hδ : 0 < δ := lt_min zero_lt_one (by linarith [neg_one_lt_cos_pi_mul hβ])
  have hdom : IntegrableOn (fun x : ℝ ↦ δ⁻¹ * x ^ α) (Set.Ioc (0 : ℝ) 1) := by
    have h1 : IntegrableOn (fun x : ℝ ↦ x ^ α) (Set.Ioc (0 : ℝ) 1) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
        (intervalIntegral.intervalIntegrable_rpow' hα.1)
    exact h1.const_mul δ⁻¹
  refine hdom.mono'
    (((continuousOn_integrand hβ).mono Set.Ioc_subset_Ioi_self).aestronglyMeasurable
      measurableSet_Ioc) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  have hx0 : 0 < x := hx.1
  have hd : δ ≤ denom β x := by
    have h1 := denom_ge_delta_mul hβ hx0.le
    nlinarith [sq_nonneg x]
  have hd0 : 0 < denom β x := lt_of_lt_of_le hδ hd
  have hnn : 0 ≤ integrand α β x := div_nonneg (Real.rpow_nonneg hx0.le α) hd0.le
  calc
    ‖integrand α β x‖ = x ^ α / denom β x := Real.norm_of_nonneg hnn
    _ ≤ x ^ α / δ := div_le_div_of_nonneg_left (Real.rpow_nonneg hx0.le α) hδ hd
    _ = δ⁻¹ * x ^ α := by ring

private lemma integrableOn_integrand_Ioi_one {α β : ℝ} (hα : α ∈ Set.Ioo (-1 : ℝ) 1)
    (hβ : β ∈ Set.Ioo (-1 : ℝ) 1) :
    IntegrableOn (integrand α β) (Set.Ioi (1 : ℝ)) := by
  set δ := min 1 (1 + Real.cos (Real.pi * β))
  have hδ : 0 < δ := lt_min zero_lt_one (by linarith [neg_one_lt_cos_pi_mul hβ])
  have hdom : IntegrableOn (fun x : ℝ ↦ δ⁻¹ * x ^ (α - 2)) (Set.Ioi (1 : ℝ)) :=
    (integrableOn_Ioi_rpow_of_lt (by linarith [hα.2] : α - 2 < -1) zero_lt_one).const_mul δ⁻¹
  refine hdom.mono'
    (((continuousOn_integrand hβ).mono (Set.Ioi_subset_Ioi zero_le_one)).aestronglyMeasurable
      measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have hx0 : 0 < x := lt_trans zero_lt_one hx
  have hd : δ * x ^ 2 ≤ denom β x := by
    have h1 := denom_ge_delta_mul hβ hx0.le
    nlinarith
  have hd0 : 0 < denom β x := denom_pos hβ hx0.le
  have hnn : 0 ≤ integrand α β x := div_nonneg (Real.rpow_nonneg hx0.le α) hd0.le
  calc
    ‖integrand α β x‖ = x ^ α / denom β x := Real.norm_of_nonneg hnn
    _ ≤ x ^ α / (δ * x ^ 2) :=
      div_le_div_of_nonneg_left (Real.rpow_nonneg hx0.le α) (mul_pos hδ (sq_pos_of_pos hx0)) hd
    _ = δ⁻¹ * x ^ (α - 2) := by
      rw [Real.rpow_sub hx0, Real.rpow_two]
      ring

private lemma integrableOn_integrand {α β : ℝ} (hα : α ∈ Set.Ioo (-1 : ℝ) 1)
    (hβ : β ∈ Set.Ioo (-1 : ℝ) 1) :
    IntegrableOn (integrand α β) (Set.Ioi (0 : ℝ)) := by
  rw [← Set.Ioc_union_Ioi_eq_Ioi zero_le_one]
  exact (integrableOn_integrand_Ioc hα hβ).union (integrableOn_integrand_Ioi_one hα hβ)

private lemma integral_Ioi_one_eq_Ioo {α β : ℝ} :
    ∫ x in Set.Ioi (1 : ℝ), integrand α β x =
      ∫ y in Set.Ioo (0 : ℝ) 1, integrand (-α) β y := by
  have himg : Inv.inv '' Set.Ioo (0 : ℝ) 1 = Set.Ioi (1 : ℝ) := by
    ext x
    simp only [Set.mem_image, Set.mem_Ioo, Set.mem_Ioi]
    constructor
    · rintro ⟨y, ⟨hy0, hy1⟩, rfl⟩
      rw [← one_div, lt_div_iff₀ hy0]
      linarith
    · intro hx
      refine ⟨x⁻¹, ⟨inv_pos.mpr (by linarith), ?_⟩, inv_inv x⟩
      rw [← one_div, div_lt_iff₀ (by linarith)]
      linarith
  rw [← himg, MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
    (fun y hy ↦ (hasDerivAt_inv hy.1.ne').hasDerivWithinAt) inv_injective.injOn]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun y hy ↦ ?_
  have hy0 : 0 < y := hy.1
  have hyne : y ≠ 0 := hy0.ne'
  simp only [smul_eq_mul, abs_neg, abs_of_nonneg (inv_nonneg.mpr (sq_nonneg y)), integrand, denom]
  rw [Real.inv_rpow hy0.le, ← Real.rpow_neg hy0.le]
  have hmul : y ^ 2 * (1 + 2 * y⁻¹ * Real.cos (Real.pi * β) + (y⁻¹) ^ 2) =
      1 + 2 * y * Real.cos (Real.pi * β) + y ^ 2 := by
    have h1 : y ^ 2 * y⁻¹ = y := by rw [sq, mul_assoc, mul_inv_cancel₀ hyne, mul_one]
    have h2 : y ^ 2 * (y⁻¹) ^ 2 = 1 := by rw [← mul_pow, mul_inv_cancel₀ hyne, one_pow]
    linear_combination 2 * Real.cos (Real.pi * β) * h1 + h2
  rw [div_eq_mul_inv, ← mul_assoc, mul_comm (y ^ 2)⁻¹, mul_assoc, ← mul_inv, hmul,
    ← div_eq_mul_inv]

private lemma f_eq_integral_Ioo {α β : ℝ} (hα : α ∈ Set.Ioo (-1 : ℝ) 1)
    (hβ : β ∈ Set.Ioo (-1 : ℝ) 1) :
    f α β = ∫ x in Set.Ioo (0 : ℝ) 1, (x ^ α + x ^ (-α)) / denom β x := by
  have hunion : Set.Ioc (0 : ℝ) 1 ∪ Set.Ioi (1 : ℝ) = Set.Ioi (0 : ℝ) :=
    Set.Ioc_union_Ioi_eq_Ioi zero_le_one
  have hsplit : f α β =
      (∫ x in Set.Ioc (0 : ℝ) 1, integrand α β x) +
      (∫ x in Set.Ioi (1 : ℝ), integrand α β x) := by
    change ∫ x in Set.Ioi (0 : ℝ), integrand α β x = _
    rw [← hunion, MeasureTheory.setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
      (integrableOn_integrand_Ioc hα hβ) (integrableOn_integrand_Ioi_one hα hβ)]
  have hIoc_eq : ∫ x in Set.Ioc (0 : ℝ) 1, integrand α β x =
      ∫ x in Set.Ioo (0 : ℝ) 1, integrand α β x :=
    (MeasureTheory.setIntegral_congr_set MeasureTheory.Ioo_ae_eq_Ioc).symm
  rw [hsplit, hIoc_eq, integral_Ioi_one_eq_Ioo]
  have hαneg : -α ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith [hα.2], by linarith [hα.1]⟩
  have hi1 : IntegrableOn (integrand α β) (Set.Ioo (0 : ℝ) 1) :=
    (integrableOn_integrand_Ioc hα hβ).mono_set Set.Ioo_subset_Ioc_self
  have hi2 : IntegrableOn (integrand (-α) β) (Set.Ioo (0 : ℝ) 1) :=
    (integrableOn_integrand_Ioc hαneg hβ).mono_set Set.Ioo_subset_Ioc_self
  rw [← MeasureTheory.integral_add hi1 hi2]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun x _ ↦ ?_
  simp only [integrand, add_div]

private lemma f_neg_right (α β : ℝ) : f α (-β) = f α β := by
  simp only [f, mul_neg, Real.cos_neg]

private lemma f_zero_left_of_pos {β : ℝ} (hβ : β ∈ Set.Ioo (0 : ℝ) 1) :
    f 0 β = Real.pi * β / Real.sin (Real.pi * β) := by
  set s := Real.sin (Real.pi * β)
  set c := Real.cos (Real.pi * β)
  have hs_pos : 0 < s := sin_pi_mul_pos hβ
  have hs_ne : s ≠ 0 := hs_pos.ne'
  have hsc : s ^ 2 + c ^ 2 = 1 := Real.sin_sq_add_cos_sq (Real.pi * β)
  have hβ' : β ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith [hβ.1], hβ.2⟩
  have hderiv : ∀ x ∈ Set.Ici (0 : ℝ),
      HasDerivAt (fun t ↦ Real.arctan ((t + c) / s) / s) (integrand 0 β x) x := by
    intro x hx
    have h1 : HasDerivAt (fun t ↦ (t + c) / s) (1 / s) x :=
      ((hasDerivAt_id x).add_const c).div_const s
    have h2 := h1.arctan.div_const s
    refine h2.congr_deriv ?_
    change 1 / (1 + ((x + c) / s) ^ 2) * (1 / s) / s = x ^ (0 : ℝ) / (1 + 2 * x * c + x ^ 2)
    rw [Real.rpow_zero]
    have hd_ne : 1 + 2 * x * c + x ^ 2 ≠ 0 := (denom_pos hβ' hx).ne'
    have hsq : 1 + ((x + c) / s) ^ 2 = (1 + 2 * x * c + x ^ 2) / s ^ 2 := by
      field_simp [hs_ne]
      linear_combination hsc
    rw [hsq]
    field_simp [hs_ne, hd_ne]
  have hint : IntegrableOn (integrand 0 β) (Set.Ioi (0 : ℝ)) :=
    integrableOn_integrand ⟨by norm_num, by norm_num⟩ hβ'
  have hlim : Filter.Tendsto (fun t ↦ Real.arctan ((t + c) / s) / s)
      Filter.atTop (nhds ((Real.pi / 2) / s)) := by
    have hlin : Filter.Tendsto (fun t : ℝ ↦ (t + c) / s) Filter.atTop Filter.atTop :=
      (Filter.tendsto_atTop_add_const_right Filter.atTop c Filter.tendsto_id).atTop_div_const hs_pos
    exact ((tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atTop).comp hlin).div_const s
  have hval : ∫ x in Set.Ioi (0 : ℝ), integrand 0 β x =
      (Real.pi / 2) / s - Real.arctan ((0 + c) / s) / s :=
    MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint hlim
  have harctan : Real.arctan ((0 + c) / s) = Real.pi / 2 - Real.pi * β := by
    rw [zero_add]
    have htan : Real.tan (Real.pi / 2 - Real.pi * β) = c / s := by
      rw [Real.tan_eq_sin_div_cos, Real.sin_pi_div_two_sub, Real.cos_pi_div_two_sub]
    rw [← htan, Real.arctan_tan]
    · nlinarith [Real.pi_pos, hβ.2]
    · nlinarith [Real.pi_pos, hβ.1]
  change ∫ x in Set.Ioi (0 : ℝ), integrand 0 β x = Real.pi * β / s
  rw [hval, harctan, ← sub_div]
  ring

private lemma f_zero_left {β : ℝ} (hβ : β ∈ Set.Ioo (-1 : ℝ) 1) (hβ0 : β ≠ 0) :
    f 0 β = Real.pi * β / Real.sin (Real.pi * β) := by
  rcases lt_or_gt_of_ne hβ0 with h | h
  · rw [← f_neg_right, f_zero_left_of_pos ⟨by linarith, by linarith [hβ.1]⟩,
      mul_neg, Real.sin_neg, neg_div_neg_eq]
  · exact f_zero_left_of_pos ⟨h, hβ.2⟩

private lemma hasSum_sin_div_denom (β : ℝ) {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    HasSum (fun n : ℕ ↦ (-1 : ℝ) ^ n * Real.sin (((n : ℝ) + 1) * Real.pi * β) * x ^ n)
      (Real.sin (Real.pi * β) / denom β x) := by
  set θ : ℝ := Real.pi * β
  set w : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
  set w' : ℂ := Complex.exp ((-(θ : ℂ)) * Complex.I)
  set z : ℂ := -(x : ℂ) * w
  have hw_norm : ‖w‖ = 1 := by
    simp [w, Complex.norm_exp]
  have hz_norm : ‖z‖ < 1 := by
    rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg hx.1.le, hw_norm, mul_one]
    exact hx.2
  have hgeom : HasSum (fun n : ℕ ↦ w * z ^ n) (w * (1 - z)⁻¹) :=
    (hasSum_geometric_of_norm_lt_one hz_norm).mul_left w
  have him := Complex.imCLM.hasSum hgeom
  simp only [Complex.imCLM_apply] at him
  have hterm : ∀ n : ℕ, (w * z ^ n).im =
      (-1 : ℝ) ^ n * Real.sin (((n : ℝ) + 1) * Real.pi * β) * x ^ n := by
    intro n
    have hzn : z ^ n = (((-1 : ℝ) ^ n * x ^ n : ℝ) : ℂ) *
        Complex.exp ((n : ℂ) * ((θ : ℂ) * Complex.I)) := by
      have hz_eq : z = ((-1 : ℂ) * (x : ℂ)) * w := by simp [z]
      rw [hz_eq, mul_pow, mul_pow, ← Complex.exp_nat_mul]
      push_cast
      rfl
    have hwz : w * z ^ n = (((-1 : ℝ) ^ n * x ^ n : ℝ) : ℂ) *
        Complex.exp (((((n : ℝ) + 1) * Real.pi * β : ℝ) : ℂ) * Complex.I) := by
      rw [hzn]
      have hexp : w * Complex.exp ((n : ℂ) * ((θ : ℂ) * Complex.I)) =
          Complex.exp (((((n : ℝ) + 1) * Real.pi * β : ℝ) : ℂ) * Complex.I) := by
        dsimp only [w, θ]
        rw [← Complex.exp_add]
        congr 1
        push_cast
        ring
      linear_combination (((-1 : ℝ) ^ n * x ^ n : ℝ) : ℂ) * hexp
    rw [hwz, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.add_im,
      Complex.add_re, Complex.I_re, Complex.I_im, mul_zero, zero_mul, add_zero, zero_add,
      mul_one]
    ring
  have hww' : w * w' = 1 := by
    rw [← Complex.exp_add]
    have h0 : (θ : ℂ) * Complex.I + -(θ : ℂ) * Complex.I = 0 := by ring
    rw [h0, Complex.exp_zero]
  have hw_add : w + w' = ((2 * Real.cos θ : ℝ) : ℂ) := by
    simp only [w, w', Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg, ← Complex.ofReal_cos]
    push_cast
    ring
  have hdenom_prod : (1 - z) * (1 + (x : ℂ) * w') = (denom β x : ℂ) := by
    have h1z : 1 - z = 1 + (x : ℂ) * w := by simp [z]
    rw [h1z]
    have hcalc : (1 + (x : ℂ) * w) * (1 + (x : ℂ) * w') =
        1 + (x : ℂ) * (w + w') + (x : ℂ) ^ 2 * (w * w') := by ring
    rw [hcalc, hw_add, hww']
    simp only [denom, θ]
    push_cast
    ring
  have hdenom_pos : 0 < denom β x := by
    dsimp only [denom]
    have hcos : -1 ≤ Real.cos (Real.pi * β) := Real.neg_one_le_cos _
    nlinarith [sq_pos_of_pos (sub_pos.mpr hx.2), hx.1]
  have h1z_ne : (1 - z) ≠ 0 := by
    intro h
    rw [h, zero_mul] at hdenom_prod
    exact hdenom_pos.ne' (Complex.ofReal_eq_zero.mp hdenom_prod.symm)
  have hsum_eq : w * (1 - z)⁻¹ = (w + (x : ℂ)) / (denom β x : ℂ) := by
    rw [eq_div_iff (Complex.ofReal_ne_zero.mpr hdenom_pos.ne'), ← hdenom_prod]
    calc
      w * (1 - z)⁻¹ * ((1 - z) * (1 + (x : ℂ) * w'))
          = w * ((1 - z)⁻¹ * (1 - z)) * (1 + (x : ℂ) * w') := by ring
      _ = w * 1 * (1 + (x : ℂ) * w') := by rw [inv_mul_cancel₀ h1z_ne]
      _ = w + (x : ℂ) * (w * w') := by ring
      _ = w + (x : ℂ) := by rw [hww', mul_one]
  have hsum_im : (w * (1 - z)⁻¹).im = Real.sin (Real.pi * β) / denom β x := by
    rw [hsum_eq, div_eq_mul_inv, ← Complex.ofReal_inv, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, zero_add, ← div_eq_mul_inv, Complex.add_im,
      Complex.ofReal_im, add_zero]
    simp only [w, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, zero_mul, add_zero, zero_add, mul_one, θ]
  rw [hsum_im] at him
  exact him.congr_fun fun n ↦ (hterm n).symm

private lemma rpow_add_rpow_neg_sub_two_nonneg {x : ℝ} (hx : 0 < x) (α : ℝ) :
    0 ≤ x ^ α + x ^ (-α) - 2 := by
  have ht : 0 < x ^ α := Real.rpow_pos_of_pos hx α
  rw [Real.rpow_neg hx.le α]
  have hmul : 0 ≤ x ^ α * (x ^ α + (x ^ α)⁻¹ - 2) := by
    rw [mul_sub, mul_add, mul_inv_cancel₀ ht.ne']
    nlinarith [sq_nonneg (x ^ α - 1)]
  exact nonneg_of_mul_nonneg_right hmul ht

private lemma integral_Ioo_rpow {r : ℝ} (hr : -1 < r) :
    ∫ x in Set.Ioo (0 : ℝ) 1, x ^ r = 1 / (r + 1) := by
  rw [MeasureTheory.setIntegral_congr_set MeasureTheory.Ioo_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one,
    integral_rpow (Or.inl hr), Real.one_rpow,
    Real.zero_rpow (by linarith : r + 1 ≠ 0), sub_zero]

private lemma integrableOn_Ioo_pow_mul_rpow_add_neg_sub_two {α : ℝ}
    (hα : α ∈ Set.Ioo (-1 : ℝ) 1) (n : ℕ) :
    IntegrableOn (fun x : ℝ ↦ x ^ n * (x ^ α + x ^ (-α) - 2)) (Set.Ioo (0 : ℝ) 1) := by
  have hr1 : -1 < (n : ℝ) + α := by linarith [hα.1, Nat.cast_nonneg (α := ℝ) n]
  have hr2 : -1 < (n : ℝ) - α := by linarith [hα.2, Nat.cast_nonneg (α := ℝ) n]
  have hr3 : -1 < (n : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hi1 : IntegrableOn (fun x : ℝ ↦ x ^ ((n : ℝ) + α)) (Set.Ioo (0 : ℝ) 1) :=
    (intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mpr hr1
  have hi2 : IntegrableOn (fun x : ℝ ↦ x ^ ((n : ℝ) - α)) (Set.Ioo (0 : ℝ) 1) :=
    (intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mpr hr2
  have hi3 : IntegrableOn (fun x : ℝ ↦ 2 * x ^ (n : ℝ)) (Set.Ioo (0 : ℝ) 1) :=
    ((intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mpr hr3).const_mul 2
  refine ((hi1.add hi2).sub hi3).congr_fun (fun x hx ↦ ?_) measurableSet_Ioo
  simp only [Pi.sub_apply, Pi.add_apply]
  have hx0 : 0 < x := hx.1
  rw [Real.rpow_add hx0, Real.rpow_sub hx0, Real.rpow_natCast, Real.rpow_neg hx0.le,
    div_eq_mul_inv]
  ring

private lemma integral_Ioo_pow_mul_rpow_add_neg_sub_two {α : ℝ}
    (hα : α ∈ Set.Ioo (-1 : ℝ) 1) (n : ℕ) :
    ∫ x in Set.Ioo (0 : ℝ) 1, x ^ n * (x ^ α + x ^ (-α) - 2) =
      2 * α ^ 2 / (((n : ℝ) + 1) * (((n : ℝ) + 1) ^ 2 - α ^ 2)) := by
  have hr1 : -1 < (n : ℝ) + α := by linarith [hα.1, Nat.cast_nonneg (α := ℝ) n]
  have hr2 : -1 < (n : ℝ) - α := by linarith [hα.2, Nat.cast_nonneg (α := ℝ) n]
  have hr3 : -1 < (n : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hi1 : IntegrableOn (fun x : ℝ ↦ x ^ ((n : ℝ) + α)) (Set.Ioo (0 : ℝ) 1) :=
    (intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mpr hr1
  have hi2 : IntegrableOn (fun x : ℝ ↦ x ^ ((n : ℝ) - α)) (Set.Ioo (0 : ℝ) 1) :=
    (intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mpr hr2
  have hi3 : IntegrableOn (fun x : ℝ ↦ 2 * x ^ (n : ℝ)) (Set.Ioo (0 : ℝ) 1) :=
    ((intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mpr hr3).const_mul 2
  have heq : Set.EqOn (fun x : ℝ ↦ x ^ n * (x ^ α + x ^ (-α) - 2))
      (fun x : ℝ ↦ x ^ ((n : ℝ) + α) + x ^ ((n : ℝ) - α) - 2 * x ^ (n : ℝ))
      (Set.Ioo (0 : ℝ) 1) := by
    intro x hx
    dsimp only
    have hx0 : 0 < x := hx.1
    rw [Real.rpow_add hx0, Real.rpow_sub hx0, Real.rpow_natCast, Real.rpow_neg hx0.le,
      div_eq_mul_inv]
    ring
  have hi12 : IntegrableOn (fun x : ℝ ↦ x ^ ((n : ℝ) + α) + x ^ ((n : ℝ) - α))
      (Set.Ioo (0 : ℝ) 1) := hi1.add hi2
  rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioo heq,
    MeasureTheory.integral_sub hi12 hi3,
    MeasureTheory.integral_add hi1 hi2,
    MeasureTheory.integral_const_mul,
    integral_Ioo_rpow hr1, integral_Ioo_rpow hr2, integral_Ioo_rpow hr3]
  have hd1 : (n : ℝ) + 1 ≠ 0 := by positivity
  have hd2 : (n : ℝ) + α + 1 ≠ 0 := by linarith
  have hd3 : (n : ℝ) - α + 1 ≠ 0 := by linarith
  have hd4 : ((n : ℝ) + 1) ^ 2 - α ^ 2 ≠ 0 := by nlinarith [hα.1, hα.2, Nat.cast_nonneg (α := ℝ) n]
  field_simp <;> ring

private lemma hasSum_sin_mul_f_sub_f_zero {α β : ℝ} (hα : α ∈ Set.Ioo (-1 : ℝ) 1)
    (hβ : β ∈ Set.Ioo (-1 : ℝ) 1) :
    HasSum
      (fun n : ℕ ↦ (-1 : ℝ) ^ n * Real.sin (((n : ℝ) + 1) * Real.pi * β) *
        (2 * α ^ 2 / (((n : ℝ) + 1) * (((n : ℝ) + 1) ^ 2 - α ^ 2))))
      (Real.sin (Real.pi * β) * (f α β - f 0 β)) := by
  let F : ℕ → ℝ → ℝ := fun n x ↦
    ((-1 : ℝ) ^ n * Real.sin (((n : ℝ) + 1) * Real.pi * β)) *
      (x ^ n * (x ^ α + x ^ (-α) - 2))
  have hF_int : ∀ n : ℕ, Integrable (F n) (volume.restrict (Set.Ioo (0 : ℝ) 1)) := fun n ↦
    (integrableOn_Ioo_pow_mul_rpow_add_neg_sub_two hα n).const_mul _
  have hF_sum : Summable (fun n : ℕ ↦ ∫ x in Set.Ioo (0 : ℝ) 1, ‖F n x‖) := by
    have h1m : 0 < 1 - α ^ 2 := by nlinarith [hα.1, hα.2]
    have hmaj : Summable (fun n : ℕ ↦ (2 * α ^ 2 / (1 - α ^ 2)) * (1 / ((n : ℝ) + 1) ^ 3)) := by
      have hp : Summable (fun n : ℕ ↦ 1 / ((n : ℝ) + 1) ^ 3) := by
        have h := Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 3)
        simpa [Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff 1).mpr h
      exact hp.mul_left _
    refine Summable.of_nonneg_of_le
      (fun n ↦ MeasureTheory.integral_nonneg fun x ↦ norm_nonneg _) (fun n ↦ ?_) hmaj
    have hle_int : ∫ x in Set.Ioo (0 : ℝ) 1, ‖F n x‖ ≤
        ∫ x in Set.Ioo (0 : ℝ) 1, x ^ n * (x ^ α + x ^ (-α) - 2) := by
      refine MeasureTheory.integral_mono_of_nonneg
        (Eventually.of_forall fun _ ↦ norm_nonneg _)
        (integrableOn_Ioo_pow_mul_rpow_add_neg_sub_two hα n) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      have hnn : 0 ≤ x ^ n * (x ^ α + x ^ (-α) - 2) :=
        mul_nonneg (pow_nonneg hx.1.le n) (rpow_add_rpow_neg_sub_two_nonneg hx.1 α)
      simp only [F, Real.norm_eq_abs, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        abs_of_nonneg hnn]
      exact mul_le_of_le_one_left hnn (Real.abs_sin_le_one _)
    rw [integral_Ioo_pow_mul_rpow_add_neg_sub_two hα n] at hle_int
    refine hle_int.trans ?_
    have hn1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hn1_pos : 0 < (n : ℝ) + 1 := by linarith
    have hsq_ge : (1 - α ^ 2) * ((n : ℝ) + 1) ^ 2 ≤ ((n : ℝ) + 1) ^ 2 - α ^ 2 := by
      have : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ 2 := by nlinarith
      nlinarith [sq_nonneg α]
    have hden_ge : (1 - α ^ 2) * ((n : ℝ) + 1) ^ 3 ≤
        ((n : ℝ) + 1) * (((n : ℝ) + 1) ^ 2 - α ^ 2) := by
      have : (1 - α ^ 2) * ((n : ℝ) + 1) ^ 3 =
          ((n : ℝ) + 1) * ((1 - α ^ 2) * ((n : ℝ) + 1) ^ 2) := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_left hsq_ge hn1_pos.le
    calc
      2 * α ^ 2 / (((n : ℝ) + 1) * (((n : ℝ) + 1) ^ 2 - α ^ 2))
          ≤ 2 * α ^ 2 / ((1 - α ^ 2) * ((n : ℝ) + 1) ^ 3) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hden_ge
      _ = (2 * α ^ 2 / (1 - α ^ 2)) * (1 / ((n : ℝ) + 1) ^ 3) := by
        rw [div_mul_div_comm, mul_one]
  have hcomm := MeasureTheory.hasSum_integral_of_summable_integral_norm hF_int hF_sum
  have hterm_eq : ∀ n : ℕ, ∫ x in Set.Ioo (0 : ℝ) 1, F n x =
      (-1 : ℝ) ^ n * Real.sin (((n : ℝ) + 1) * Real.pi * β) *
        (2 * α ^ 2 / (((n : ℝ) + 1) * (((n : ℝ) + 1) ^ 2 - α ^ 2))) := by
    intro n
    dsimp only [F]
    rw [MeasureTheory.integral_const_mul, integral_Ioo_pow_mul_rpow_add_neg_sub_two hα n]
  have htsum_eq : ∫ x in Set.Ioo (0 : ℝ) 1, (∑' n : ℕ, F n x) =
      Real.sin (Real.pi * β) * (f α β - f 0 β) := by
    have hpt : Set.EqOn (fun x ↦ ∑' n : ℕ, F n x)
        (fun x ↦ Real.sin (Real.pi * β) *
          ((x ^ α + x ^ (-α)) / denom β x - (x ^ (0 : ℝ) + x ^ (-(0 : ℝ))) / denom β x))
        (Set.Ioo (0 : ℝ) 1) := by
      intro x hx
      have hxs : HasSum (fun n : ℕ ↦ F n x)
          ((Real.sin (Real.pi * β) / denom β x) * (x ^ α + x ^ (-α) - 2)) := by
        have h1 := (hasSum_sin_div_denom β hx).mul_right (x ^ α + x ^ (-α) - 2)
        refine h1.congr_fun fun n ↦ ?_
        dsimp only [F]
        ring
      dsimp only
      rw [hxs.tsum_eq]
      simp only [Real.rpow_zero, neg_zero]
      ring
    rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioo hpt,
      MeasureTheory.integral_const_mul]
    have h0 : (0 : ℝ) ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    have hαneg : -α ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith [hα.2], by linarith [hα.1]⟩
    have hiα : IntegrableOn (fun x : ℝ ↦ (x ^ α + x ^ (-α)) / denom β x) (Set.Ioo (0 : ℝ) 1) := by
      have h1 := ((integrableOn_integrand_Ioc hα hβ).mono_set Set.Ioo_subset_Ioc_self).add
        ((integrableOn_integrand_Ioc hαneg hβ).mono_set Set.Ioo_subset_Ioc_self)
      refine h1.congr_fun (fun x _ ↦ ?_) measurableSet_Ioo
      simp only [Pi.add_apply, integrand, add_div]
    have hi0 : IntegrableOn (fun x : ℝ ↦ (x ^ (0 : ℝ) + x ^ (-(0 : ℝ))) / denom β x)
        (Set.Ioo (0 : ℝ) 1) := by
      have h1 := ((integrableOn_integrand_Ioc h0 hβ).mono_set Set.Ioo_subset_Ioc_self).add
        ((integrableOn_integrand_Ioc h0 hβ).mono_set Set.Ioo_subset_Ioc_self)
      refine h1.congr_fun (fun x _ ↦ ?_) measurableSet_Ioo
      simp only [Pi.add_apply, integrand, neg_zero, add_div]
    rw [MeasureTheory.integral_sub hiα hi0, ← f_eq_integral_Ioo hα hβ, ← f_eq_integral_Ioo h0 hβ]
  rw [htsum_eq] at hcomm
  exact hcomm.congr_fun fun n ↦ (hterm_eq n).symm

private lemma fourier_two_coe_apply (k : ℤ) (t : ℝ) :
    fourier (T := (2 : ℝ)) k (t : AddCircle (2 : ℝ)) =
      (Real.cos ((k : ℝ) * Real.pi * t) : ℂ) +
        (Real.sin ((k : ℝ) * Real.pi * t) : ℂ) * Complex.I := by
  rw [fourier_coe_apply]
  have hexp : 2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (t : ℂ) / (2 : ℝ) =
      (((k : ℝ) * Real.pi * t : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [hexp, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]

private lemma intervalIntegral_neg_one_one_odd {h : ℝ → ℝ} (hodd : ∀ t, h (-t) = -h t) :
    ∫ t in (-1 : ℝ)..1, h t = 0 := by
  have h1 : ∫ t in (-1 : ℝ)..1, h (-t) = ∫ t in (-1 : ℝ)..1, h t := by
    simpa using intervalIntegral.integral_comp_neg (a := (-1 : ℝ)) (b := 1) h
  have h2 : ∫ t in (-1 : ℝ)..1, h (-t) = -(∫ t in (-1 : ℝ)..1, h t) := by
    simp_rw [hodd, intervalIntegral.integral_neg]
  linarith

private lemma intervalIntegral_neg_one_one_even {h : ℝ → ℝ} (hc : Continuous h)
    (heven : ∀ t, h (-t) = h t) :
    ∫ t in (-1 : ℝ)..1, h t = 2 * ∫ t in (0 : ℝ)..1, h t := by
  have hsplit : (∫ t in (-1 : ℝ)..0, h t) + ∫ t in (0 : ℝ)..1, h t = ∫ t in (-1 : ℝ)..1, h t :=
    intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable (-1) 0) (hc.intervalIntegrable 0 1)
  have hneg : ∫ t in (-1 : ℝ)..0, h t = ∫ t in (0 : ℝ)..1, h t := by
    have h1 := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := 1) h
    simpa [heven] using h1.symm
  linarith

private lemma integral_mul_sin_int_pi {k : ℤ} (hk : k ≠ 0) :
    ∫ t in (0 : ℝ)..1, t * Real.sin ((k : ℝ) * Real.pi * t) =
      -((-1 : ℝ) ^ k) / ((k : ℝ) * Real.pi) := by
  set c : ℝ := (k : ℝ) * Real.pi
  have hc_ne : c ≠ 0 := mul_ne_zero (Int.cast_ne_zero.mpr hk) Real.pi_ne_zero
  let F : ℝ → ℝ := fun t ↦ -t * Real.cos (c * t) / c + Real.sin (c * t) / c ^ 2
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt F (t * Real.sin (c * t)) t := by
    intro t _
    have hct : HasDerivAt (fun x ↦ c * x) (c * 1) t := (hasDerivAt_id t).const_mul c
    have hcos : HasDerivAt (fun x ↦ Real.cos (c * x)) (-Real.sin (c * t) * (c * 1)) t :=
      (Real.hasDerivAt_cos (c * t)).comp t hct
    have hsin : HasDerivAt (fun x ↦ Real.sin (c * x)) (Real.cos (c * t) * (c * 1)) t :=
      (Real.hasDerivAt_sin (c * t)).comp t hct
    have h1 : HasDerivAt (fun x ↦ -x * Real.cos (c * x) / c)
        (((-1) * Real.cos (c * t) + (-t) * (-Real.sin (c * t) * (c * 1))) / c) t :=
      (((hasDerivAt_id t).neg).mul hcos).div_const c
    have h2 : HasDerivAt (fun x ↦ Real.sin (c * x) / c ^ 2)
        (Real.cos (c * t) * (c * 1) / c ^ 2) t :=
      hsin.div_const (c ^ 2)
    refine (h1.add h2).congr_deriv ?_
    field_simp <;> ring
  have hint : IntervalIntegrable (fun t ↦ t * Real.sin (c * t)) volume 0 1 :=
    (continuous_id.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id))).intervalIntegrable
      0 1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp only [F, mul_one, mul_zero, Real.sin_zero, Real.cos_zero, neg_zero, zero_mul, zero_div,
    add_zero, sub_zero, c, Real.cos_int_mul_pi, Real.sin_int_mul_pi]
  ring

private lemma integral_sin_mul_sin_int_pi {α : ℝ} (hα : α ∈ Set.Ioo (-1 : ℝ) 1)
    {k : ℤ} (hk : k ≠ 0) :
    ∫ t in (0 : ℝ)..1, Real.sin (Real.pi * α * t) * Real.sin ((k : ℝ) * Real.pi * t) =
      -((-1 : ℝ) ^ k) * Real.sin (Real.pi * α) * (k : ℝ) / (Real.pi * ((k : ℝ) ^ 2 - α ^ 2)) := by
  set a : ℝ := ((k : ℝ) - α) * Real.pi
  set b : ℝ := ((k : ℝ) + α) * Real.pi
  have hk_abs : (1 : ℝ) ≤ |(k : ℝ)| := by
    have h1 : (1 : ℤ) ≤ |k| := Int.one_le_abs hk
    exact_mod_cast h1
  have hka : (k : ℝ) - α ≠ 0 := by
    rcases le_or_gt 0 (k : ℝ) with h | h
    · rw [abs_of_nonneg h] at hk_abs; linarith [hα.2]
    · rw [abs_of_neg h] at hk_abs; linarith [hα.1]
  have hkb : (k : ℝ) + α ≠ 0 := by
    rcases le_or_gt 0 (k : ℝ) with h | h
    · rw [abs_of_nonneg h] at hk_abs; linarith [hα.1]
    · rw [abs_of_neg h] at hk_abs; linarith [hα.2]
  have ha_ne : a ≠ 0 := mul_ne_zero hka Real.pi_ne_zero
  have hb_ne : b ≠ 0 := mul_ne_zero hkb Real.pi_ne_zero
  let F : ℝ → ℝ := fun t ↦ (Real.sin (a * t) / a - Real.sin (b * t) / b) / 2
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt F (Real.sin (Real.pi * α * t) * Real.sin ((k : ℝ) * Real.pi * t)) t := by
    intro t _
    have hat : HasDerivAt (fun x ↦ a * x) (a * 1) t := (hasDerivAt_id t).const_mul a
    have hbt : HasDerivAt (fun x ↦ b * x) (b * 1) t := (hasDerivAt_id t).const_mul b
    have h1 : HasDerivAt (fun x ↦ Real.sin (a * x) / a) (Real.cos (a * t) * (a * 1) / a) t :=
      ((Real.hasDerivAt_sin (a * t)).comp t hat).div_const a
    have h2 : HasDerivAt (fun x ↦ Real.sin (b * x) / b) (Real.cos (b * t) * (b * 1) / b) t :=
      ((Real.hasDerivAt_sin (b * t)).comp t hbt).div_const b
    refine ((h1.sub h2).div_const 2).congr_deriv ?_
    have hcos_a : Real.cos (a * t) =
        Real.cos ((k : ℝ) * Real.pi * t) * Real.cos (Real.pi * α * t) +
          Real.sin ((k : ℝ) * Real.pi * t) * Real.sin (Real.pi * α * t) := by
      have : a * t = (k : ℝ) * Real.pi * t - Real.pi * α * t := by dsimp [a]; ring
      rw [this, Real.cos_sub]
    have hcos_b : Real.cos (b * t) =
        Real.cos ((k : ℝ) * Real.pi * t) * Real.cos (Real.pi * α * t) -
          Real.sin ((k : ℝ) * Real.pi * t) * Real.sin (Real.pi * α * t) := by
      have : b * t = (k : ℝ) * Real.pi * t + Real.pi * α * t := by dsimp [b]; ring
      rw [this, Real.cos_add]
    rw [mul_one, mul_one, mul_div_cancel_right₀ _ ha_ne, mul_div_cancel_right₀ _ hb_ne,
      hcos_a, hcos_b]
    ring
  have hint : IntervalIntegrable
      (fun t ↦ Real.sin (Real.pi * α * t) * Real.sin ((k : ℝ) * Real.pi * t)) volume 0 1 :=
    ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).mul
      (Real.continuous_sin.comp (continuous_const.mul continuous_id))).intervalIntegrable 0 1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp only [F, mul_one, mul_zero, Real.sin_zero, zero_div, sub_self, sub_zero]
  have hsin_a : Real.sin a = -((-1 : ℝ) ^ k * Real.sin (Real.pi * α)) := by
    have : a = (k : ℝ) * Real.pi - Real.pi * α := by dsimp [a]; ring
    rw [this, Real.sin_int_mul_pi_sub]
  have hsin_b : Real.sin b = (-1 : ℝ) ^ k * Real.sin (Real.pi * α) := by
    have : b = Real.pi * α + (k : ℝ) * Real.pi := by dsimp [b]; ring
    rw [this, Real.sin_add_int_mul_pi]
  rw [hsin_a, hsin_b]
  have hsq_ne : (k : ℝ) ^ 2 - α ^ 2 ≠ 0 := by
    have : (k : ℝ) ^ 2 - α ^ 2 = ((k : ℝ) - α) * ((k : ℝ) + α) := by ring
    rw [this]
    exact mul_ne_zero hka hkb
  have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
  dsimp only [a, b]
  field_simp <;> ring

private lemma f_closed_form {α β : ℝ} (hα : α ∈ Set.Ioo (-1 : ℝ) 1) (hα0 : α ≠ 0)
    (hβ : β ∈ Set.Ioo (-1 : ℝ) 1) (hβ0 : β ≠ 0) :
    f α β = Real.pi * Real.sin (Real.pi * α * β) /
      (Real.sin (Real.pi * α) * Real.sin (Real.pi * β)) := by
  haveI : Fact ((0 : ℝ) < 2) := ⟨by norm_num⟩
  have hsinα : Real.sin (Real.pi * α) ≠ 0 := sin_pi_mul_ne_zero hα hα0
  have hsinβ : Real.sin (Real.pi * β) ≠ 0 := sin_pi_mul_ne_zero hβ hβ0
  let gR : ℝ → ℝ := fun t ↦ Real.pi * Real.sin (Real.pi * α * t) / Real.sin (Real.pi * α) -
    Real.pi * t
  let gC : ℝ → ℂ := fun t ↦ (gR t : ℂ)
  have hgR_cont : Continuous gR := by
    dsimp only [gR]
    exact ((continuous_const.mul
      (Real.continuous_sin.comp (continuous_const.mul continuous_id))).div_const _).sub
      (continuous_const.mul continuous_id)
  have hgR_odd : ∀ t, gR (-t) = -gR t := by
    intro t
    simp only [gR, mul_neg, Real.sin_neg]
    ring
  have hgR_ends : gR (-1) = gR (-1 + 2) := by
    have h1 : gR 1 = 0 := by
      simp only [gR, mul_one, mul_div_cancel_right₀ Real.pi hsinα, sub_self]
    have hm1 : gR (-1) = 0 := by
      rw [hgR_odd 1, h1, neg_zero]
    rw [show (-1 : ℝ) + 2 = 1 by norm_num, h1, hm1]
  have hgC_ends : gC (-1) = gC (-1 + 2) := congrArg (fun r : ℝ ↦ (r : ℂ)) hgR_ends
  let G : C(AddCircle (2 : ℝ), ℂ) :=
    ⟨AddCircle.liftIoc (2 : ℝ) (-1 : ℝ) gC,
      AddCircle.liftIoc_continuous hgC_ends (Complex.continuous_ofReal.comp hgR_cont).continuousOn⟩
  have hcoeff_eq_int : ∀ k : ℤ, fourierCoeff G k =
      ((1 / 2 : ℝ) : ℂ) *
        ∫ t in (-1 : ℝ)..1, fourier (T := (2 : ℝ)) (-k) (t : AddCircle (2 : ℝ)) * (gR t : ℂ) := by
    intro k
    rw [fourierCoeff_eq_intervalIntegral G k (-1), Complex.real_smul]
    congr 1
    have hcongr : ∫ t in (-1 : ℝ)..(-1 + 2),
          fourier (T := (2 : ℝ)) (-k) (t : AddCircle (2 : ℝ)) • G (t : AddCircle (2 : ℝ)) =
        ∫ t in (-1 : ℝ)..(-1 + 2),
          fourier (T := (2 : ℝ)) (-k) (t : AddCircle (2 : ℝ)) * (gR t : ℂ) := by
      rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ -1 + 2),
        intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ -1 + 2)]
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
      change fourier (T := (2 : ℝ)) (-k) (t : AddCircle (2 : ℝ)) •
          AddCircle.liftIoc (2 : ℝ) (-1 : ℝ) gC (t : AddCircle (2 : ℝ)) = _
      rw [AddCircle.liftIoc_coe_apply ht, smul_eq_mul]
    rw [hcongr, show (-1 : ℝ) + 2 = 1 by norm_num]
  have hcoeff_split : ∀ k : ℤ, fourierCoeff G k =
      -Complex.I * ((∫ t in (0 : ℝ)..1, Real.sin ((k : ℝ) * Real.pi * t) * gR t : ℝ) : ℂ) := by
    intro k
    rw [hcoeff_eq_int k]
    have hfn : ∀ t : ℝ,
        fourier (T := (2 : ℝ)) (-k) (t : AddCircle (2 : ℝ)) * (gR t : ℂ) =
          ((Real.cos ((k : ℝ) * Real.pi * t) * gR t : ℝ) : ℂ) -
            ((Real.sin ((k : ℝ) * Real.pi * t) * gR t : ℝ) : ℂ) * Complex.I := by
      intro t
      rw [fourier_two_coe_apply (-k) t]
      simp only [Int.cast_neg, neg_mul, Real.cos_neg, Real.sin_neg]
      push_cast
      ring
    simp_rw [hfn]
    have hc_cos : Continuous (fun t : ℝ ↦ Real.cos ((k : ℝ) * Real.pi * t) * gR t) :=
      (Real.continuous_cos.comp (continuous_const.mul continuous_id)).mul hgR_cont
    have hc_sin : Continuous (fun t : ℝ ↦ Real.sin ((k : ℝ) * Real.pi * t) * gR t) :=
      (Real.continuous_sin.comp (continuous_const.mul continuous_id)).mul hgR_cont
    have hi_cos : IntervalIntegrable
        (fun t : ℝ ↦ ((Real.cos ((k : ℝ) * Real.pi * t) * gR t : ℝ) : ℂ)) volume (-1) 1 :=
      (Complex.continuous_ofReal.comp hc_cos).intervalIntegrable (-1) 1
    have hi_sin : IntervalIntegrable
        (fun t : ℝ ↦ ((Real.sin ((k : ℝ) * Real.pi * t) * gR t : ℝ) : ℂ) * Complex.I)
        volume (-1) 1 :=
      ((Complex.continuous_ofReal.comp hc_sin).mul continuous_const).intervalIntegrable (-1) 1
    rw [intervalIntegral.integral_sub hi_cos hi_sin,
      intervalIntegral.integral_mul_const,
      intervalIntegral.integral_ofReal,
      intervalIntegral.integral_ofReal]
    have hcos_zero : ∫ t in (-1 : ℝ)..1, Real.cos ((k : ℝ) * Real.pi * t) * gR t = 0 := by
      refine intervalIntegral_neg_one_one_odd fun t ↦ ?_
      rw [mul_neg, Real.cos_neg, hgR_odd]
      ring
    have hsin_even : ∫ t in (-1 : ℝ)..1, Real.sin ((k : ℝ) * Real.pi * t) * gR t =
        2 * ∫ t in (0 : ℝ)..1, Real.sin ((k : ℝ) * Real.pi * t) * gR t := by
      refine intervalIntegral_neg_one_one_even hc_sin fun t ↦ ?_
      rw [mul_neg, Real.sin_neg, hgR_odd]
      ring
    rw [hcos_zero, hsin_even]
    push_cast
    ring
  have hcoeff_zero : fourierCoeff G 0 = 0 := by
    rw [hcoeff_split 0]
    simp
  have hcoeff_ne : ∀ k : ℤ, k ≠ 0 → fourierCoeff G k =
      Complex.I * (((-1 : ℝ) ^ k * α ^ 2 / ((k : ℝ) * ((k : ℝ) ^ 2 - α ^ 2)) : ℝ) : ℂ) := by
    intro k hk
    rw [hcoeff_split k]
    have hreal : ∫ t in (0 : ℝ)..1, Real.sin ((k : ℝ) * Real.pi * t) * gR t =
        -((-1 : ℝ) ^ k * α ^ 2 / ((k : ℝ) * ((k : ℝ) ^ 2 - α ^ 2))) := by
      have hsub_fn : ∀ t : ℝ, Real.sin ((k : ℝ) * Real.pi * t) * gR t =
          (Real.pi / Real.sin (Real.pi * α)) *
            (Real.sin (Real.pi * α * t) * Real.sin ((k : ℝ) * Real.pi * t)) -
          Real.pi * (t * Real.sin ((k : ℝ) * Real.pi * t)) := by
        intro t
        dsimp only [gR]
        ring
      simp_rw [hsub_fn]
      have hi1 : IntervalIntegrable
          (fun t : ℝ ↦ (Real.pi / Real.sin (Real.pi * α)) *
            (Real.sin (Real.pi * α * t) * Real.sin ((k : ℝ) * Real.pi * t))) volume 0 1 :=
        (continuous_const.mul
          ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).mul
            (Real.continuous_sin.comp (continuous_const.mul continuous_id)))).intervalIntegrable 0 1
      have hi2 : IntervalIntegrable
          (fun t : ℝ ↦ Real.pi * (t * Real.sin ((k : ℝ) * Real.pi * t))) volume 0 1 :=
        (continuous_const.mul
          (continuous_id.mul
            (Real.continuous_sin.comp (continuous_const.mul continuous_id)))).intervalIntegrable 0 1
      rw [intervalIntegral.integral_sub hi1 hi2,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        integral_sin_mul_sin_int_pi hα hk, integral_mul_sin_int_pi hk]
      have hk_ne : (k : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hk
      have hk_abs : (1 : ℝ) ≤ |(k : ℝ)| := by
        have h1 : (1 : ℤ) ≤ |k| := Int.one_le_abs hk
        exact_mod_cast h1
      have hsq_ne : (k : ℝ) ^ 2 - α ^ 2 ≠ 0 := by
        have hksq : (1 : ℝ) ≤ (k : ℝ) ^ 2 := by
          rw [← sq_abs (k : ℝ)]
          nlinarith
        nlinarith [hα.1, hα.2]
      have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
      field_simp <;> ring
    rw [hreal]
    push_cast
    ring
  have hsumm : Summable (fourierCoeff G) := by
    have h1m : 0 < 1 - α ^ 2 := by nlinarith [hα.1, hα.2]
    have hmaj : Summable (fun k : ℤ ↦ (α ^ 2 / (1 - α ^ 2)) * (1 / (k : ℝ) ^ 2)) :=
      (Real.summable_one_div_int_pow.mpr (by norm_num : 1 < 2)).mul_left _
    refine hmaj.of_norm_bounded fun k ↦ ?_
    by_cases hk : k = 0
    · subst hk
      rw [hcoeff_zero, norm_zero]
      positivity
    · rw [hcoeff_ne k hk, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_div, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul, abs_of_nonneg (sq_nonneg α)]
      have hk_abs : (1 : ℝ) ≤ |(k : ℝ)| := by
        have h1 : (1 : ℤ) ≤ |k| := Int.one_le_abs hk
        exact_mod_cast h1
      have hksq : (1 : ℝ) ≤ (k : ℝ) ^ 2 := by
        rw [← sq_abs (k : ℝ)]
        nlinarith
      have hdiff_pos : 0 < (k : ℝ) ^ 2 - α ^ 2 := by nlinarith [hα.1, hα.2]
      have hdiff_ge : (1 - α ^ 2) * (k : ℝ) ^ 2 ≤ (k : ℝ) ^ 2 - α ^ 2 := by
        nlinarith [sq_nonneg α]
      rw [abs_mul, abs_of_pos hdiff_pos]
      have hden_ge : (1 - α ^ 2) * (k : ℝ) ^ 2 ≤ |(k : ℝ)| * ((k : ℝ) ^ 2 - α ^ 2) := by
        nlinarith
      calc
        α ^ 2 / (|(k : ℝ)| * ((k : ℝ) ^ 2 - α ^ 2))
            ≤ α ^ 2 / ((1 - α ^ 2) * (k : ℝ) ^ 2) :=
          div_le_div_of_nonneg_left (sq_nonneg α) (mul_pos h1m (by linarith [hksq])) hden_ge
        _ = (α ^ 2 / (1 - α ^ 2)) * (1 / (k : ℝ) ^ 2) := by
          rw [div_mul_div_comm, mul_one]
  have hpt_sum := has_pointwise_sum_fourier_series_of_summable hsumm (β : AddCircle (2 : ℝ))
  let u : ℤ → ℂ := fun k ↦ fourierCoeff G k • fourier (T := (2 : ℝ)) k (β : AddCircle (2 : ℝ))
  have hu0 : u 0 = 0 := by simp [u, hcoeff_zero]
  have hsum_nat : HasSum (fun n : ℕ ↦ u (n : ℤ) + u (-(n : ℤ))) (G (β : AddCircle (2 : ℝ))) := by
    have h1 : HasSum (fun n : ℕ ↦ u (n : ℤ) + u (-(n : ℤ)))
        (G (β : AddCircle (2 : ℝ)) + u 0) := hpt_sum.nat_add_neg
    rwa [hu0, add_zero] at h1
  have hsum_pos : HasSum (fun m : ℕ ↦ u ((m + 1 : ℕ) : ℤ) + u (-((m + 1 : ℕ) : ℤ)))
      (G (β : AddCircle (2 : ℝ))) := by
    have h1 := (hasSum_nat_add_iff' (f := fun n : ℕ ↦ u (n : ℤ) + u (-(n : ℤ))) 1).mpr hsum_nat
    have hval : G (β : AddCircle (2 : ℝ)) - ∑ i ∈ Finset.range 1, (u (i : ℤ) + u (-(i : ℤ))) =
        G (β : AddCircle (2 : ℝ)) := by
      simp [hu0]
    rwa [hval] at h1
  have hsum_re := Complex.reCLM.hasSum hsum_pos
  simp only [Complex.reCLM_apply] at hsum_re
  have hGβ : (G (β : AddCircle (2 : ℝ))).re = gR β := by
    have hβ_ioc : β ∈ Set.Ioc (-1 : ℝ) (-1 + 2) := ⟨hβ.1, by linarith [hβ.2]⟩
    change (AddCircle.liftIoc (2 : ℝ) (-1 : ℝ) gC (β : AddCircle (2 : ℝ))).re = gR β
    rw [AddCircle.liftIoc_coe_apply hβ_ioc]
    exact Complex.ofReal_re (gR β)
  have hterm_re : ∀ m : ℕ,
      (u ((m + 1 : ℕ) : ℤ) + u (-((m + 1 : ℕ) : ℤ))).re =
        (-1 : ℝ) ^ m * Real.sin (((m : ℝ) + 1) * Real.pi * β) *
          (2 * α ^ 2 / (((m : ℝ) + 1) * (((m : ℝ) + 1) ^ 2 - α ^ 2))) := by
    intro m
    set k : ℤ := ((m + 1 : ℕ) : ℤ)
    have hk_ne : k ≠ 0 := Int.natCast_ne_zero.mpr (Nat.succ_ne_zero m)
    have hnk_ne : -k ≠ 0 := neg_ne_zero.mpr hk_ne
    have hpow1 : (-1 : ℝ) ^ k = -((-1 : ℝ) ^ m) := by
      simp only [k, zpow_natCast, pow_succ]
      ring
    have hpow2 : (-1 : ℝ) ^ (-k) = -((-1 : ℝ) ^ m) := by
      rw [zpow_neg, hpow1, inv_neg, ← inv_pow, inv_neg, inv_one]
    have hk_real : (k : ℝ) = (m : ℝ) + 1 := by simp [k]
    set A : ℝ := (-1 : ℝ) ^ m * α ^ 2 / (((m : ℝ) + 1) * (((m : ℝ) + 1) ^ 2 - α ^ 2))
    have hc1 : fourierCoeff G k = Complex.I * ((-A : ℝ) : ℂ) := by
      rw [hcoeff_ne k hk_ne]
      congr 2
      simp only [A, hpow1, hk_real]
      ring
    have hc2 : fourierCoeff G (-k) = Complex.I * (A : ℂ) := by
      rw [hcoeff_ne (-k) hnk_ne]
      congr 2
      simp only [A, Int.cast_neg, hpow2, hk_real, neg_sq, neg_mul, div_neg, neg_div, neg_neg]
    dsimp only [u]
    rw [smul_eq_mul, smul_eq_mul, hc1, hc2,
      fourier_two_coe_apply k β, fourier_two_coe_apply (-k) β]
    simp only [Int.cast_neg, neg_mul, Real.cos_neg, Real.sin_neg, hk_real,
      Complex.add_re, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.add_im, Complex.neg_re, Complex.neg_im,
      mul_zero, zero_mul, sub_zero, zero_sub, add_zero, zero_add, one_mul, mul_one]
    dsimp only [A]
    ring
  rw [hGβ] at hsum_re
  have hsum_re' : HasSum
      (fun m : ℕ ↦ (-1 : ℝ) ^ m * Real.sin (((m : ℝ) + 1) * Real.pi * β) *
        (2 * α ^ 2 / (((m : ℝ) + 1) * (((m : ℝ) + 1) ^ 2 - α ^ 2))))
      (gR β) :=
    hsum_re.congr_fun fun m ↦ (hterm_re m).symm
  have heq_sums : Real.sin (Real.pi * β) * (f α β - f 0 β) = gR β :=
    (hasSum_sin_mul_f_sub_f_zero hα hβ).unique hsum_re'
  rw [f_zero_left hβ hβ0] at heq_sums
  dsimp only [gR] at heq_sums
  have hmul_eq : Real.sin (Real.pi * β) * f α β =
      Real.pi * Real.sin (Real.pi * α * β) / Real.sin (Real.pi * α) := by
    have hcancel : Real.sin (Real.pi * β) * (Real.pi * β / Real.sin (Real.pi * β)) =
        Real.pi * β := mul_div_cancel₀ _ hsinβ
    linarith [mul_sub (Real.sin (Real.pi * β)) (f α β) (Real.pi * β / Real.sin (Real.pi * β))]
  rw [eq_div_iff (mul_ne_zero hsinα hsinβ)]
  calc
    f α β * (Real.sin (Real.pi * α) * Real.sin (Real.pi * β))
        = Real.sin (Real.pi * α) * (Real.sin (Real.pi * β) * f α β) := by ring
    _ = Real.sin (Real.pi * α) *
          (Real.pi * Real.sin (Real.pi * α * β) / Real.sin (Real.pi * α)) := by rw [hmul_eq]
    _ = Real.pi * Real.sin (Real.pi * α * β) := mul_div_cancel₀ _ hsinα

private lemma f_zero_right {α : ℝ} (hα : α ∈ Set.Ioo (-1 : ℝ) 1) (hα0 : α ≠ 0) :
    f α 0 = f 0 α := by
  let βseq : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 2)
  have hβ_pos : ∀ n : ℕ, 0 < βseq n := fun n ↦ by
    dsimp only [βseq]
    positivity
  have hβ_le_half : ∀ n : ℕ, βseq n ≤ 1 / 2 := fun n ↦ by
    dsimp only [βseq]
    have hn : (2 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    exact one_div_le_one_div_of_le (by norm_num) hn
  have hβ_mem : ∀ n : ℕ, βseq n ∈ Set.Ioo (-1 : ℝ) 1 := fun n ↦
    ⟨by linarith [hβ_pos n], by linarith [hβ_le_half n]⟩
  have hβ_tendsto : Filter.Tendsto βseq Filter.atTop (nhds 0) := by
    have hden : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) + 2) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_add_const_right Filter.atTop (2 : ℝ) tendsto_natCast_atTop_atTop
    exact (tendsto_const_nhds (x := (1 : ℝ))).div_atTop hden
  have hlim_int : Filter.Tendsto (fun n : ℕ ↦ f α (βseq n)) Filter.atTop (nhds (f α 0)) := by
    refine MeasureTheory.tendsto_integral_of_dominated_convergence (integrand α (1 / 2))
      ?_ ?_ ?_ ?_
    · intro n
      exact (continuousOn_integrand (hβ_mem n)).aestronglyMeasurable measurableSet_Ioi
    · exact integrableOn_integrand hα ⟨by norm_num, by norm_num⟩
    · intro n
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      have hx0 : 0 < x := hx
      have hcos_nn : 0 ≤ Real.cos (Real.pi * βseq n) := by
        refine Real.cos_nonneg_of_mem_Icc ⟨?_, ?_⟩
        · nlinarith [Real.pi_pos, hβ_pos n]
        · nlinarith [Real.pi_pos, hβ_le_half n]
      have hd_half : denom (1 / 2) x = 1 + x ^ 2 := by
        simp only [denom, mul_one_div, Real.cos_pi_div_two, mul_zero, add_zero]
      have hd_ge : denom (1 / 2) x ≤ denom (βseq n) x := by
        rw [hd_half]
        dsimp only [denom]
        nlinarith
      have hnn : 0 ≤ integrand α (βseq n) x :=
        div_nonneg (Real.rpow_nonneg hx0.le α) (denom_pos (hβ_mem n) hx0.le).le
      change ‖integrand α (βseq n) x‖ ≤ integrand α (1 / 2) x
      rw [Real.norm_of_nonneg hnn]
      exact div_le_div_of_nonneg_left (Real.rpow_nonneg hx0.le α)
        (denom_pos ⟨by norm_num, by norm_num⟩ hx0.le) hd_ge
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      have hx0 : 0 < x := hx
      have hd0 : denom 0 x ≠ 0 := (denom_pos ⟨by norm_num, by norm_num⟩ hx0.le).ne'
      have hcont : ContinuousAt (fun b : ℝ ↦ integrand α b x) 0 := by
        refine ContinuousAt.div continuousAt_const ?_ hd0
        exact (((continuous_const.add
          (continuous_const.mul (Real.continuous_cos.comp
            (continuous_const.mul continuous_id)))).add continuous_const)).continuousAt
      exact hcont.tendsto.comp hβ_tendsto
  have hlim_rhs : Filter.Tendsto (fun n : ℕ ↦ f α (βseq n)) Filter.atTop
      (nhds (Real.pi * α / Real.sin (Real.pi * α))) := by
    have hrewrite : ∀ n : ℕ, f α (βseq n) =
        (Real.pi * α / Real.sin (Real.pi * α)) *
          (Real.sinc (Real.pi * α * βseq n) / Real.sinc (Real.pi * βseq n)) := by
      intro n
      have hβne : βseq n ≠ 0 := (hβ_pos n).ne'
      rw [f_closed_form hα hα0 (hβ_mem n) hβne,
        Real.sinc_of_ne_zero (mul_ne_zero (mul_ne_zero Real.pi_ne_zero hα0) hβne),
        Real.sinc_of_ne_zero (mul_ne_zero Real.pi_ne_zero hβne)]
      have hsinα : Real.sin (Real.pi * α) ≠ 0 := sin_pi_mul_ne_zero hα hα0
      have hsinβ : Real.sin (Real.pi * βseq n) ≠ 0 := sin_pi_mul_ne_zero (hβ_mem n) hβne
      have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
      field_simp <;> ring
    simp_rw [hrewrite]
    have hs1 : Filter.Tendsto (fun n : ℕ ↦ Real.sinc (Real.pi * α * βseq n))
        Filter.atTop (nhds 1) := by
      have h0 : Filter.Tendsto (fun n : ℕ ↦ Real.pi * α * βseq n) Filter.atTop (nhds 0) := by
        simpa using hβ_tendsto.const_mul (Real.pi * α)
      have h1 := (Real.continuous_sinc.continuousAt (x := 0)).tendsto.comp h0
      rw [Real.sinc_zero] at h1
      exact h1
    have hs2 : Filter.Tendsto (fun n : ℕ ↦ Real.sinc (Real.pi * βseq n))
        Filter.atTop (nhds 1) := by
      have h0 : Filter.Tendsto (fun n : ℕ ↦ Real.pi * βseq n) Filter.atTop (nhds 0) := by
        simpa using hβ_tendsto.const_mul Real.pi
      have h1 := (Real.continuous_sinc.continuousAt (x := 0)).tendsto.comp h0
      rw [Real.sinc_zero] at h1
      exact h1
    simpa using (tendsto_const_nhds (x := Real.pi * α / Real.sin (Real.pi * α))).mul
      (hs1.div hs2 one_ne_zero)
  rw [tendsto_nhds_unique hlim_int hlim_rhs, f_zero_left hα hα0]

end Helpers

end OMA.S_mo_242734

theorem OMA.solution : type_of% @OMA.S_mo_242734.main := by
  intro α hα β hβ
  refine ⟨?_, fun hα0 hβ0 ↦ OMA.S_mo_242734.f_closed_form hα hα0 hβ hβ0⟩
  by_cases hα0 : α = 0
  · subst hα0
    by_cases hβ0 : β = 0
    · subst hβ0; rfl
    · exact (OMA.S_mo_242734.f_zero_right hβ hβ0).symm
  · by_cases hβ0 : β = 0
    · subst hβ0
      exact OMA.S_mo_242734.f_zero_right hα hα0
    · rw [OMA.S_mo_242734.f_closed_form hα hα0 hβ hβ0,
        OMA.S_mo_242734.f_closed_form hβ hβ0 hα hα0]
      have h1 : Real.pi * α * β = Real.pi * β * α := by ring
      rw [h1, mul_comm (Real.sin (Real.pi * α)) (Real.sin (Real.pi * β))]
