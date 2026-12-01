import OMAStatements.S_mo_357089
import Mathlib

open OMA.S_mo_357089
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology Real

private lemma lpNorm_two_eq (x : Fin 2 → ℝ) :
    OMA.S_mo_357089.lpNorm 2 x = Real.sqrt (x 0 ^ 2 + x 1 ^ 2) := by
  unfold OMA.S_mo_357089.lpNorm
  rw [Fin.sum_univ_two, Real.sqrt_eq_rpow]
  have h0 : |x 0| ^ (2 : ℝ) = x 0 ^ 2 := by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq_abs]
  have h1 : |x 1| ^ (2 : ℝ) = x 1 ^ 2 := by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq_abs]
  rw [h0, h1]

private lemma lpNorm_four_eq (x : Fin 2 → ℝ) :
    OMA.S_mo_357089.lpNorm 4 x = (x 0 ^ 4 + x 1 ^ 4) ^ (1 / 4 : ℝ) := by
  unfold OMA.S_mo_357089.lpNorm
  rw [Fin.sum_univ_two]
  have h0 : |x 0| ^ (4 : ℝ) = x 0 ^ 4 := by
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have : |x 0| ^ 4 = (|x 0| ^ 2) ^ 2 := by ring
    rw [this, sq_abs]; ring
  have h1 : |x 1| ^ (4 : ℝ) = x 1 ^ 4 := by
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have : |x 1| ^ 4 = (|x 1| ^ 2) ^ 2 := by ring
    rw [this, sq_abs]; ring
  rw [h0, h1]

private lemma lpNorm_nonneg (p : ℝ) {n : ℕ} (x : Fin n → ℝ) : 0 ≤ OMA.S_mo_357089.lpNorm p x := by
  unfold OMA.S_mo_357089.lpNorm
  exact Real.rpow_nonneg (Finset.sum_nonneg fun i _ => Real.rpow_nonneg (abs_nonneg _) _) _

private lemma lpNorm_two_le_sum (x : Fin 2 → ℝ) :
    lpNorm 2 x ≤ |x 0| + |x 1| := by
  rw [lpNorm_two_eq]
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  have h0 : x 0 ^ 2 = |x 0| ^ 2 := (sq_abs _).symm
  have h1 : x 1 ^ 2 = |x 1| ^ 2 := (sq_abs _).symm
  nlinarith [abs_nonneg (x 0), abs_nonneg (x 1)]

private lemma lpNorm_four_le_two (x : Fin 2 → ℝ) :
    lpNorm 4 x ≤ lpNorm 2 x := by
  rw [lpNorm_four_eq, lpNorm_two_eq, Real.sqrt_eq_rpow]
  have hle : x 0 ^ 4 + x 1 ^ 4 ≤ (x 0 ^ 2 + x 1 ^ 2) ^ 2 := by
    nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
  have h1 : (x 0 ^ 4 + x 1 ^ 4) ^ (1 / 4 : ℝ) ≤ ((x 0 ^ 2 + x 1 ^ 2) ^ 2) ^ (1 / 4 : ℝ) :=
    Real.rpow_le_rpow (by positivity) hle (by norm_num)
  have h2 : ((x 0 ^ 2 + x 1 ^ 2) ^ 2) ^ (1 / 4 : ℝ) = (x 0 ^ 2 + x 1 ^ 2) ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_natCast (x 0 ^ 2 + x 1 ^ 2) 2, ← Real.rpow_mul (by positivity)]
    norm_num
  linarith

private lemma lpNorm_four_lt_two {x : Fin 2 → ℝ} (h0 : x 0 ≠ 0) (h1 : x 1 ≠ 0) :
    lpNorm 4 x < lpNorm 2 x := by
  rw [lpNorm_four_eq, lpNorm_two_eq, Real.sqrt_eq_rpow]
  have hlt : x 0 ^ 4 + x 1 ^ 4 < (x 0 ^ 2 + x 1 ^ 2) ^ 2 := by
    have hp0 : 0 < x 0 ^ 2 := sq_pos_of_ne_zero h0
    have hp1 : 0 < x 1 ^ 2 := sq_pos_of_ne_zero h1
    nlinarith
  have h1' : (x 0 ^ 4 + x 1 ^ 4) ^ (1 / 4 : ℝ) < ((x 0 ^ 2 + x 1 ^ 2) ^ 2) ^ (1 / 4 : ℝ) :=
    Real.rpow_lt_rpow (by positivity) hlt (by norm_num)
  have h2 : ((x 0 ^ 2 + x 1 ^ 2) ^ 2) ^ (1 / 4 : ℝ) = (x 0 ^ 2 + x 1 ^ 2) ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_natCast (x 0 ^ 2 + x 1 ^ 2) 2, ← Real.rpow_mul (by positivity)]
    norm_num
  linarith

private lemma abs_zero_le_lpNorm_four (x : Fin 2 → ℝ) :
    |x 0| ≤ lpNorm 4 x := by
  rw [lpNorm_four_eq]
  have hle : |x 0| ^ 4 ≤ x 0 ^ 4 + x 1 ^ 4 := by
    have : |x 0| ^ 4 = x 0 ^ 4 := by
      have : |x 0| ^ 4 = (|x 0| ^ 2) ^ 2 := by ring
      rw [this, sq_abs]; ring
    rw [this]
    exact le_add_of_nonneg_right (by positivity)
  have h1 : (|x 0| ^ 4) ^ (1 / 4 : ℝ) ≤ (x 0 ^ 4 + x 1 ^ 4) ^ (1 / 4 : ℝ) :=
    Real.rpow_le_rpow (by positivity) hle (by norm_num)
  have h2 : (|x 0| ^ 4) ^ (1 / 4 : ℝ) = |x 0| := by
    rw [← Real.rpow_natCast |x 0| 4, ← Real.rpow_mul (abs_nonneg _)]
    norm_num
  linarith

private lemma integrable_lpNorm_two_and_four :
    let μ : Measure (Fin 2 → ℝ) := Measure.pi (fun _ : Fin 2 => gaussianReal 0 1)
    Integrable (lpNorm 2) μ ∧ Integrable (lpNorm 4) μ := by
  intro μ
  have habs : ∀ i : Fin 2, Integrable (fun x : Fin 2 → ℝ => |x i|) μ := by
    intro i
    have hid : Integrable (fun t : ℝ => |t|) (gaussianReal 0 1) :=
      (memLp_id_gaussianReal (μ := 0) (v := 1) 1).integrable (by norm_num) |>.abs
    exact (measurePreserving_eval (fun _ : Fin 2 => gaussianReal 0 1) i).integrable_comp_of_integrable hid
  have hsum : Integrable (fun x : Fin 2 → ℝ => |x 0| + |x 1|) μ := (habs 0).add (habs 1)
  have hc2 : Continuous (lpNorm 2 : (Fin 2 → ℝ) → ℝ) := by
    have : (lpNorm 2 : (Fin 2 → ℝ) → ℝ) = fun x => Real.sqrt (x 0 ^ 2 + x 1 ^ 2) :=
      funext lpNorm_two_eq
    rw [this]; fun_prop
  have hc4 : Continuous (lpNorm 4 : (Fin 2 → ℝ) → ℝ) := by
    have : (lpNorm 4 : (Fin 2 → ℝ) → ℝ) = fun x => (x 0 ^ 4 + x 1 ^ 4) ^ (1 / 4 : ℝ) :=
      funext lpNorm_four_eq
    rw [this]
    exact (Real.continuous_rpow_const (by norm_num)).comp (by fun_prop)
  refine ⟨hsum.mono' hc2.aestronglyMeasurable ?_, hsum.mono' hc4.aestronglyMeasurable ?_⟩
  · exact Eventually.of_forall fun x => by
      rw [Real.norm_of_nonneg (lpNorm_nonneg 2 x)]
      exact lpNorm_two_le_sum x
  · exact Eventually.of_forall fun x => by
      rw [Real.norm_of_nonneg (lpNorm_nonneg 4 x)]
      exact (lpNorm_four_le_two x).trans (lpNorm_two_le_sum x)

private lemma mean_lpNorm_four_lt_two :
    let μ : Measure (Fin 2 → ℝ) := Measure.pi (fun _ : Fin 2 => gaussianReal 0 1)
    (∫ y, lpNorm 4 y ∂μ) < ∫ y, lpNorm 2 y ∂μ := by
  intro μ
  obtain ⟨hi2, hi4⟩ := integrable_lpNorm_two_and_four
  have hsub : Integrable (fun y => lpNorm 2 y - lpNorm 4 y) μ := hi2.sub hi4
  have hnn : 0 ≤ fun y : Fin 2 → ℝ => lpNorm 2 y - lpNorm 4 y :=
    fun y => sub_nonneg.mpr (lpNorm_four_le_two y)
  have hpos : 0 < ∫ y, (lpNorm 2 y - lpNorm 4 y) ∂μ := by
    rw [integral_pos_iff_support_of_nonneg hnn hsub]
    have hsub_set : Set.pi Set.univ (fun _ : Fin 2 => Ioi (0 : ℝ)) ⊆
        Function.support (fun y : Fin 2 → ℝ => lpNorm 2 y - lpNorm 4 y) := by
      intro y hy
      simp only [Function.mem_support, ne_eq, sub_eq_zero]
      have h0 : 0 < y 0 := hy 0 (mem_univ _)
      have h1 : 0 < y 1 := hy 1 (mem_univ _)
      exact ne_of_gt (lpNorm_four_lt_two (ne_of_gt h0) (ne_of_gt h1))
    refine lt_of_lt_of_le ?_ (measure_mono hsub_set)
    rw [Measure.pi_pi]
    have hgpos : 0 < gaussianReal 0 1 (Ioi (0 : ℝ)) := by
      rw [gaussianReal_apply 0 one_ne_zero, setLIntegral_pos_iff (measurable_gaussianPDF 0 1),
        Function.support_eq_univ (fun x => (gaussianPDF_pos 0 one_ne_zero x).ne'), univ_inter,
        Real.volume_Ioi]
      exact ENNReal.zero_lt_top
    rw [Fin.prod_univ_two]
    exact ENNReal.mul_pos hgpos.ne' hgpos.ne'
  rw [integral_sub hi2 hi4] at hpos
  linarith

private lemma tail_lpNorm_two_eq (r : ℝ) (hr : 0 < r) :
    let μ : Measure (Fin 2 → ℝ) := Measure.pi (fun _ : Fin 2 => gaussianReal 0 1)
    μ {x | r < lpNorm 2 x} = ENNReal.ofReal (Real.exp (-(r ^ 2 / 2))) := by
  intro μ
  set g : Measure ℝ := gaussianReal 0 1
  set S : Set (ℝ × ℝ) := {p | r < Real.sqrt (p.1 ^ 2 + p.2 ^ 2)}
  have hS_meas : MeasurableSet S :=
    measurableSet_lt measurable_const (by fun_prop)
  have hmp := measurePreserving_piFinTwo (fun _ : Fin 2 => g)
  have hpre : {x : Fin 2 → ℝ | r < lpNorm 2 x} =
      (MeasurableEquiv.piFinTwo (fun _ : Fin 2 => ℝ)) ⁻¹' S := by
    ext x
    simp only [mem_ofPred_eq, mem_preimage, S, lpNorm_two_eq, MeasurableEquiv.piFinTwo_apply]
  rw [hpre, hmp.measure_preimage hS_meas.nullMeasurableSet]
  have hg_wd : g = volume.withDensity (gaussianPDF 0 1) := gaussianReal_of_var_ne_zero 0 one_ne_zero
  rw [hg_wd, prod_withDensity (measurable_gaussianPDF 0 1) (measurable_gaussianPDF 0 1),
    ← Measure.volume_eq_prod, withDensity_apply _ hS_meas]
  rw [← lintegral_indicator hS_meas]
  rw [← lintegral_comp_polarCoord_symm]
  have htarget : polarCoord.target = Ioi (0 : ℝ) ×ˢ Ioo (-π) π := rfl
  rw [htarget]
  have hmeas_int : Measurable (fun p : ℝ × ℝ =>
      ENNReal.ofReal p.1 • S.indicator (fun q : ℝ × ℝ => gaussianPDF 0 1 q.1 * gaussianPDF 0 1 q.2)
        (polarCoord.symm p)) := by
    refine Measurable.smul (ENNReal.measurable_ofReal.comp measurable_fst) ?_
    exact ((measurable_gaussianPDF 0 1).comp measurable_fst |>.mul
      ((measurable_gaussianPDF 0 1).comp measurable_snd)).indicator hS_meas
      |>.comp continuous_polarCoord_symm.measurable
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict, lintegral_prod _ hmeas_int.aemeasurable]
  have hinner : ∀ ρ : ℝ, ρ ∈ Ioi (0 : ℝ) →
      ∫⁻ θ in Ioo (-π) π,
        ENNReal.ofReal ρ • S.indicator (fun q : ℝ × ℝ => gaussianPDF 0 1 q.1 * gaussianPDF 0 1 q.2)
          (polarCoord.symm (ρ, θ)) =
      (Ioi r).indicator (fun ρ => ENNReal.ofReal (ρ * Real.exp (-(ρ ^ 2 / 2)))) ρ := by
    intro ρ hρ
    have hρ0 : 0 < ρ := hρ
    have hpt : ∀ θ : ℝ,
        ENNReal.ofReal ρ • S.indicator (fun q : ℝ × ℝ => gaussianPDF 0 1 q.1 * gaussianPDF 0 1 q.2)
          (polarCoord.symm (ρ, θ)) =
        (Ioi r).indicator (fun ρ => ENNReal.ofReal ((2 * π)⁻¹ * (ρ * Real.exp (-(ρ ^ 2 / 2))))) ρ := by
      intro θ
      have hsq : (polarCoord.symm (ρ, θ)).1 ^ 2 + (polarCoord.symm (ρ, θ)).2 ^ 2 = ρ ^ 2 := by
        change (ρ * Real.cos θ) ^ 2 + (ρ * Real.sin θ) ^ 2 = ρ ^ 2
        calc (ρ * Real.cos θ) ^ 2 + (ρ * Real.sin θ) ^ 2
            = ρ ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
          _ = ρ ^ 2 * 1 := by rw [Real.cos_sq_add_sin_sq]
          _ = ρ ^ 2 := mul_one _
      have hsqrt : Real.sqrt ((polarCoord.symm (ρ, θ)).1 ^ 2 + (polarCoord.symm (ρ, θ)).2 ^ 2) = ρ := by
        rw [hsq, Real.sqrt_sq hρ0.le]
      have hmem : polarCoord.symm (ρ, θ) ∈ S ↔ ρ ∈ Ioi r := by
        simp only [S, mem_ofPred_eq, mem_Ioi, hsqrt]
      by_cases hρr : ρ ∈ Ioi r
      · rw [indicator_of_mem (hmem.mpr hρr), indicator_of_mem hρr]
        simp only [smul_eq_mul, gaussianPDF, gaussianPDFReal_def, NNReal.coe_one, mul_one, sub_zero]
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hρ0.le]
        congr 1
        have hsqrt_sq : (√(2 * π))⁻¹ * (√(2 * π))⁻¹ = (2 * π)⁻¹ := by
          rw [← mul_inv, Real.mul_self_sqrt (by positivity)]
        have hexp : Real.exp (-(polarCoord.symm (ρ, θ)).1 ^ 2 / 2) *
            Real.exp (-(polarCoord.symm (ρ, θ)).2 ^ 2 / 2) = Real.exp (-(ρ ^ 2 / 2)) := by
          rw [← Real.exp_add]
          congr 1
          linarith [hsq]
        calc ρ * (((√(2 * π))⁻¹ * Real.exp (-(polarCoord.symm (ρ, θ)).1 ^ 2 / 2)) *
              ((√(2 * π))⁻¹ * Real.exp (-(polarCoord.symm (ρ, θ)).2 ^ 2 / 2)))
            = ρ * (((√(2 * π))⁻¹ * (√(2 * π))⁻¹) *
              (Real.exp (-(polarCoord.symm (ρ, θ)).1 ^ 2 / 2) *
               Real.exp (-(polarCoord.symm (ρ, θ)).2 ^ 2 / 2))) := by ring
          _ = ρ * ((2 * π)⁻¹ * Real.exp (-(ρ ^ 2 / 2))) := by rw [hsqrt_sq, hexp]
          _ = (2 * π)⁻¹ * (ρ * Real.exp (-(ρ ^ 2 / 2))) := by ring
      · rw [indicator_of_notMem (mt hmem.mp hρr), indicator_of_notMem hρr, smul_zero]
    simp_rw [hpt]
    rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioo]
    by_cases hρr : ρ ∈ Ioi r
    · rw [indicator_of_mem hρr, indicator_of_mem hρr]
      rw [show π - -π = 2 * π by ring]
      rw [← ENNReal.ofReal_mul (by positivity)]
      congr 1
      have h2pi : (2 * π : ℝ) ≠ 0 := by positivity
      field_simp [h2pi]
    · rw [indicator_of_notMem hρr, indicator_of_notMem hρr, zero_mul]
  rw [setLIntegral_congr_fun measurableSet_Ioi hinner]
  rw [lintegral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi,
    Ioi_inter_Ioi, max_eq_left hr.le]
  have hderiv : ∀ x ∈ Ici r, HasDerivAt (fun t : ℝ => -Real.exp (-(t ^ 2 / 2)))
      (x * Real.exp (-(x ^ 2 / 2))) x := by
    intro x _
    have h1 : HasDerivAt (fun t : ℝ => -(t ^ 2 / 2)) (-x) x := by
      have h0 : HasDerivAt (fun t : ℝ => t ^ 2 / 2) x x := by
        simpa using (hasDerivAt_pow 2 x).div_const 2
      exact h0.fun_neg
    have h2 : HasDerivAt (fun t : ℝ => Real.exp (-(t ^ 2 / 2))) (Real.exp (-(x ^ 2 / 2)) * (-x)) x :=
      h1.exp
    have h3 : HasDerivAt (fun t : ℝ => -Real.exp (-(t ^ 2 / 2))) (-(Real.exp (-(x ^ 2 / 2)) * (-x))) x :=
      h2.fun_neg
    simpa [mul_comm] using h3
  have hnn_int : ∀ x ∈ Ioi r, 0 ≤ x * Real.exp (-(x ^ 2 / 2)) :=
    fun x hx => mul_nonneg (hr.trans hx).le (Real.exp_pos _).le
  have htend : Tendsto (fun t : ℝ => -Real.exp (-(t ^ 2 / 2))) atTop (𝓝 0) := by
    have hsq : Tendsto (fun t : ℝ => t ^ 2 / 2) atTop atTop := by
      have := (tendsto_pow_atTop (show 2 ≠ 0 by norm_num)).atTop_div_const (show (0 : ℝ) < 2 by norm_num)
      exact this
    have hexp : Tendsto (fun t : ℝ => Real.exp (-(t ^ 2 / 2))) atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp hsq
    simpa using hexp.neg
  have hint_on : IntegrableOn (fun x : ℝ => x * Real.exp (-(x ^ 2 / 2))) (Ioi r) :=
    integrableOn_Ioi_deriv_of_nonneg' hderiv hnn_int htend
  have hint_eq : ∫ x in Ioi r, x * Real.exp (-(x ^ 2 / 2)) = Real.exp (-(r ^ 2 / 2)) := by
    rw [integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hnn_int htend]
    ring
  rw [← ofReal_integral_eq_lintegral_ofReal hint_on
    ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall hnn_int)), hint_eq]

private lemma tail_lpNorm_four_ge (a δ : ℝ) (ha : 0 < a) (hδ : 0 < δ) :
    let μ : Measure (Fin 2 → ℝ) := Measure.pi (fun _ : Fin 2 => gaussianReal 0 1)
    ENNReal.ofReal (δ * (√(2 * π))⁻¹ * Real.exp (-((a + δ) ^ 2 / 2))) ≤ μ {x | a < lpNorm 4 x} := by
  intro μ
  have hsub : {x : Fin 2 → ℝ | x 0 ∈ Ioo a (a + δ)} ⊆ {x : Fin 2 → ℝ | a < lpNorm 4 x} := by
    intro x hx
    simp only [mem_ofPred_eq, mem_Ioo] at hx ⊢
    have h1 : a < |x 0| := by
      rw [abs_of_pos (ha.trans hx.1)]
      exact hx.1
    exact lt_of_lt_of_le h1 (abs_zero_le_lpNorm_four x)
  refine le_trans ?_ (measure_mono hsub)
  have hmp := measurePreserving_eval (fun _ : Fin 2 => gaussianReal 0 1) (0 : Fin 2)
  change ENNReal.ofReal _ ≤ μ ((Function.eval (0 : Fin 2)) ⁻¹' Ioo a (a + δ))
  rw [hmp.measure_preimage measurableSet_Ioo.nullMeasurableSet]
  rw [gaussianReal_apply_eq_integral 0 one_ne_zero]
  apply ENNReal.ofReal_le_ofReal
  have hbound : ∀ x ∈ Ioo a (a + δ),
      (√(2 * π))⁻¹ * Real.exp (-((a + δ) ^ 2 / 2)) ≤ gaussianPDFReal 0 1 x := by
    intro x hx
    rw [gaussianPDFReal_def]
    simp only [NNReal.coe_one, mul_one, sub_zero]
    gcongr
    have h1 : x ^ 2 ≤ (a + δ) ^ 2 := by
      nlinarith [hx.1, hx.2, ha, hδ]
    linarith
  have hint_g : IntegrableOn (gaussianPDFReal 0 1) (Ioo a (a + δ)) :=
    (integrable_gaussianPDFReal 0 1).integrableOn
  have hint_c : IntegrableOn (fun _ : ℝ => (√(2 * π))⁻¹ * Real.exp (-((a + δ) ^ 2 / 2)))
      (Ioo a (a + δ)) :=
    integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top.ne)
  have hle := setIntegral_mono_on hint_c hint_g measurableSet_Ioo hbound
  rw [setIntegral_const, Measure.real, Real.volume_Ioo,
    ENNReal.toReal_ofReal (by linarith), show a + δ - a = δ by ring, smul_eq_mul] at hle
  linarith

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_357089.main) := by
  intro hmain
  set μ : Measure (Fin 2 → ℝ) := Measure.pi (fun _ : Fin 2 => gaussianReal 0 1)
  set m2 : ℝ := ∫ y, lpNorm 2 y ∂μ
  set m4 : ℝ := ∫ y, lpNorm 4 y ∂μ
  have hm4_nn : 0 ≤ m4 := integral_nonneg fun y => lpNorm_nonneg 4 y
  have hm4_lt_m2 : m4 < m2 := mean_lpNorm_four_lt_two
  set δ : ℝ := (m2 - m4) / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  set C : ℝ := √(2 * π) / δ + 1
  have hC : 0 < C := by positivity
  set t : ℝ := max (m2 + 1) ((Real.log C + δ ^ 2 / 2) / δ + 1)
  have ht_gt_m2 : m2 < t := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have ht_pos : 0 < t := lt_of_le_of_lt (hm4_nn.trans hm4_lt_m2.le) ht_gt_m2
  have hspec := hmain 2 (by norm_num) 4 2 (by norm_num) (by norm_num) t ht_pos
  have hset2 : {x : Fin 2 → ℝ | |lpNorm 2 x - m2| > t} = {x : Fin 2 → ℝ | t + m2 < lpNorm 2 x} := by
    ext x
    simp only [mem_ofPred_eq, gt_iff_lt]
    constructor
    · intro hx
      rcases lt_abs.mp hx with h1 | h2
      · linarith
      · linarith [lpNorm_nonneg 2 x, ht_gt_m2]
    · intro hx
      exact lt_abs.mpr (Or.inl (by linarith))
  have hset4 : {x : Fin 2 → ℝ | t + m4 < lpNorm 4 x} ⊆ {x : Fin 2 → ℝ | |lpNorm 4 x - m4| > t} := by
    intro x hx
    simp only [mem_ofPred_eq, gt_iff_lt] at hx ⊢
    exact lt_abs.mpr (Or.inl (by linarith))
  have hle_tail : μ {x | t + m4 < lpNorm 4 x} ≤ μ {x | t + m2 < lpNorm 2 x} := by
    calc μ {x | t + m4 < lpNorm 4 x}
        ≤ μ {x | |lpNorm 4 x - m4| > t} := measure_mono hset4
      _ ≤ μ {x | |lpNorm 2 x - m2| > t} := hspec
      _ = μ {x | t + m2 < lpNorm 2 x} := by rw [hset2]
  have hupper := tail_lpNorm_two_eq (t + m2) (by linarith)
  have hlower := tail_lpNorm_four_ge (t + m4) δ (by linarith) hδ
  have hcomb : ENNReal.ofReal (δ * (√(2 * π))⁻¹ * Real.exp (-((t + m4 + δ) ^ 2 / 2))) ≤
      ENNReal.ofReal (Real.exp (-((t + m2) ^ 2 / 2))) := by
    calc ENNReal.ofReal (δ * (√(2 * π))⁻¹ * Real.exp (-((t + m4 + δ) ^ 2 / 2)))
        ≤ μ {x | t + m4 < lpNorm 4 x} := hlower
      _ ≤ μ {x | t + m2 < lpNorm 2 x} := hle_tail
      _ = ENNReal.ofReal (Real.exp (-((t + m2) ^ 2 / 2))) := hupper
  have hreal : δ * (√(2 * π))⁻¹ * Real.exp (-((t + m4 + δ) ^ 2 / 2)) ≤
      Real.exp (-((t + m2) ^ 2 / 2)) :=
    (ENNReal.ofReal_le_ofReal_iff (Real.exp_pos _).le).mp hcomb
  have htm : t + m4 + δ = t + m2 - δ := by
    simp only [δ]; ring
  rw [htm] at hreal
  have ht_log : (Real.log C + δ ^ 2 / 2) / δ < t :=
    lt_of_lt_of_le (by linarith) (le_max_right _ _)
  have hexp_arg : Real.log C < (t + m2) ^ 2 / 2 - (t + m2 - δ) ^ 2 / 2 := by
    have h1 : Real.log C + δ ^ 2 / 2 < δ * t := by
      rwa [div_lt_iff₀ hδ, mul_comm] at ht_log
    have h2 : (t + m2) ^ 2 / 2 - (t + m2 - δ) ^ 2 / 2 = δ * t + δ * m2 - δ ^ 2 / 2 := by ring
    have hm2_nn : 0 ≤ m2 := hm4_nn.trans hm4_lt_m2.le
    nlinarith
  have hC_lt : C < Real.exp ((t + m2) ^ 2 / 2 - (t + m2 - δ) ^ 2 / 2) := by
    rw [← Real.exp_log hC]
    exact Real.exp_lt_exp.mpr hexp_arg
  have hratio : √(2 * π) / δ < Real.exp ((t + m2) ^ 2 / 2 - (t + m2 - δ) ^ 2 / 2) := by
    linarith [hC_lt]
  have hsq2pi : 0 < √(2 * π) := Real.sqrt_pos.mpr (by positivity)
  have hcontrad : Real.exp (-((t + m2) ^ 2 / 2)) <
      δ * (√(2 * π))⁻¹ * Real.exp (-((t + m2 - δ) ^ 2 / 2)) := by
    have h1 : Real.exp ((t + m2) ^ 2 / 2 - (t + m2 - δ) ^ 2 / 2) =
        Real.exp (-((t + m2 - δ) ^ 2 / 2)) / Real.exp (-((t + m2) ^ 2 / 2)) := by
      rw [← Real.exp_sub]; congr 1; ring
    rw [h1, div_lt_div_iff₀ hδ (Real.exp_pos _)] at hratio
    have h2 : Real.exp (-((t + m2) ^ 2 / 2)) * √(2 * π) <
        δ * Real.exp (-((t + m2 - δ) ^ 2 / 2)) := by linarith
    have h3 : Real.exp (-((t + m2) ^ 2 / 2)) <
        δ * Real.exp (-((t + m2 - δ) ^ 2 / 2)) * (√(2 * π))⁻¹ := by
      rwa [lt_mul_inv_iff₀ hsq2pi]
    linarith
  linarith
