import OMAStatements.S_mo_336902
import Mathlib

open MeasureTheory ProbabilityTheory OMA.S_mo_336902

private lemma integrable_sq_mul_gaussianPDFReal (m : ℝ) {v : NNReal} (hv : v ≠ 0) :
    Integrable (fun s : ℝ => gaussianPDFReal m v s * (s - m) ^ 2) := by
  have hmem : MemLp (fun x : ℝ => x - m) 2 (gaussianReal m v) :=
    (memLp_id_gaussianReal 2).sub (memLp_const m)
  have hint : Integrable (fun x : ℝ => (x - m) ^ 2) (gaussianReal m v) :=
    hmem.integrable_sq
  rw [gaussianReal_of_var_ne_zero m hv] at hint
  have hmeas : Measurable (gaussianPDF m v) := by
    rw [gaussianPDF_def]
    exact (measurable_gaussianPDFReal m v).ennreal_ofReal
  have hlt : ∀ᵐ x ∂volume, gaussianPDF m v x < ⊤ := by
    filter_upwards with x
    rw [gaussianPDF_def]
    exact ENNReal.ofReal_lt_top
  rw [integrable_withDensity_iff hmeas hlt] at hint
  refine hint.congr (Filter.Eventually.of_forall fun x => ?_)
  dsimp only
  rw [gaussianPDF_def]
  dsimp only
  rw [ENNReal.toReal_ofReal (gaussianPDFReal_nonneg m v x), mul_comm]

private lemma integral_sq_mul_gaussianPDFReal (m : ℝ) {v : NNReal} (hv : v ≠ 0) :
    ∫ s : ℝ, gaussianPDFReal m v s * (s - m) ^ 2 = (v : ℝ) := by
  have h := variance_fun_id_gaussianReal (μ := m) (v := v)
  rw [variance_eq_integral (X := fun x : ℝ => x) measurable_id.aemeasurable,
    integral_id_gaussianReal, integral_gaussianReal_eq_integral_smul hv] at h
  simpa [smul_eq_mul] using h

private lemma gaussianPDFReal_le_inv_sqrt (m : ℝ) {v : NNReal} (hv : v ≠ 0) (s : ℝ) :
    gaussianPDFReal m v s ≤ (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹ := by
  rw [gaussianPDFReal_def]
  have hvpos : (0 : ℝ) < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  have hsqrt : 0 ≤ (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹ := by positivity
  have hexp : Real.exp (-(s - m) ^ 2 / (2 * (v : ℝ))) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)
  calc
    (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹ * Real.exp (-(s - m) ^ 2 / (2 * (v : ℝ)))
        ≤ (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹ * 1 :=
      mul_le_mul_of_nonneg_left hexp hsqrt
    _ = (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹ := mul_one _

private lemma log_gaussianPDFReal (m : ℝ) {v : NNReal} (hv : v ≠ 0) (s : ℝ) :
    Real.log (gaussianPDFReal m v s) =
      -Real.log (Real.sqrt (2 * Real.pi * (v : ℝ))) - (s - m) ^ 2 / (2 * (v : ℝ)) := by
  rw [gaussianPDFReal_def]
  have hvpos : (0 : ℝ) < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  have hsqrt_pos : 0 < Real.sqrt (2 * Real.pi * (v : ℝ)) := by positivity
  rw [Real.log_mul (inv_ne_zero hsqrt_pos.ne') (Real.exp_ne_zero _),
    Real.log_inv, Real.log_exp]
  ring

private lemma conditionalEntropyDiff_le {N : ℕ} (hN : 1 ≤ N) (μ : Fin N → ℝ)
    {σ : ℝ} (hσ : 0 < σ) :
    conditionalEntropyDiff μ σ ≤
      Real.log (Real.sqrt (2 * Real.pi * σ ^ 2)) + 1 / 2 := by
  set v : NNReal := ⟨σ ^ 2, sq_nonneg σ⟩
  have hv : v ≠ 0 := by
    intro h
    have h0 : σ ^ 2 = 0 := congrArg NNReal.toReal h
    exact (pow_ne_zero 2 hσ.ne') h0
  have hv_coe : (v : ℝ) = σ ^ 2 := rfl
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hsqrt_pos : 0 < Real.sqrt (2 * Real.pi * (v : ℝ)) := by
    rw [hv_coe]
    positivity
  have hterm : ∀ g : Fin N,
      ∫ s : ℝ, jointDensity μ σ g s * Real.log ((1 / (N : ℝ)) / marginalDensity μ σ s) ≤
        (1 / (N : ℝ)) * (Real.log (Real.sqrt (2 * Real.pi * (v : ℝ))) + 1 / 2) := by
    intro g
    set h₁ : ℝ → ℝ := fun s =>
      jointDensity μ σ g s * Real.log ((1 / (N : ℝ)) / marginalDensity μ σ s)
    set h₂ : ℝ → ℝ := fun s =>
      jointDensity μ σ g s *
        (Real.log (Real.sqrt (2 * Real.pi * (v : ℝ))) + (s - μ g) ^ 2 / (2 * (v : ℝ)))
    set c₀ : ℝ := Real.log ((1 / (N : ℝ)) * Real.sqrt (2 * Real.pi * (v : ℝ)))
    set h₀ : ℝ → ℝ := fun s => jointDensity μ σ g s * c₀
    have hjd_pos : ∀ (g' : Fin N) (s : ℝ), 0 < jointDensity μ σ g' s := by
      intro g' s
      exact mul_pos (div_pos one_pos hNpos) (gaussianPDFReal_pos (μ g') v s hv)
    have hmd_ge : ∀ s : ℝ, jointDensity μ σ g s ≤ marginalDensity μ σ s := by
      intro s
      exact Finset.single_le_sum (fun g' _ => (hjd_pos g' s).le) (Finset.mem_univ g)
    have hmd_pos : ∀ s : ℝ, 0 < marginalDensity μ σ s := fun s =>
      lt_of_lt_of_le (hjd_pos g s) (hmd_ge s)
    have hmd_le : ∀ s : ℝ, marginalDensity μ σ s ≤ (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹ := by
      intro s
      calc
        marginalDensity μ σ s
            = ∑ g' : Fin N, (1 / (N : ℝ)) * gaussianPDFReal (μ g') v s := rfl
        _ ≤ ∑ _g' : Fin N, (1 / (N : ℝ)) * (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹ := by
            refine Finset.sum_le_sum fun g' _ => ?_
            exact mul_le_mul_of_nonneg_left (gaussianPDFReal_le_inv_sqrt (μ g') hv s) (by positivity)
        _ = (N : ℝ) * ((1 / (N : ℝ)) * (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹) := by
            simp [Finset.sum_const, nsmul_eq_mul]
        _ = (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹ := by field_simp
    have h_le : ∀ s : ℝ, h₁ s ≤ h₂ s := by
      intro s
      refine mul_le_mul_of_nonneg_left ?_ (hjd_pos g s).le
      have hratio : (1 / (N : ℝ)) / marginalDensity μ σ s ≤ (gaussianPDFReal (μ g) v s)⁻¹ := by
        have h1 : (1 / (N : ℝ)) / marginalDensity μ σ s ≤
            (1 / (N : ℝ)) / jointDensity μ σ g s :=
          div_le_div_of_nonneg_left (by positivity) (hjd_pos g s) (hmd_ge s)
        have h2 : (1 / (N : ℝ)) / jointDensity μ σ g s = (gaussianPDFReal (μ g) v s)⁻¹ := by
          unfold jointDensity
          have h1N : (1 / (N : ℝ)) ≠ 0 := by positivity
          field_simp
          rfl
        linarith
      have hlog : Real.log ((1 / (N : ℝ)) / marginalDensity μ σ s) ≤
          Real.log ((gaussianPDFReal (μ g) v s)⁻¹) :=
        Real.log_le_log (div_pos (div_pos one_pos hNpos) (hmd_pos s)) hratio
      rw [Real.log_inv, log_gaussianPDFReal (μ g) hv s] at hlog
      linarith
    have h_ge : ∀ s : ℝ, h₀ s ≤ h₁ s := by
      intro s
      refine mul_le_mul_of_nonneg_left ?_ (hjd_pos g s).le
      have hratio : (1 / (N : ℝ)) * Real.sqrt (2 * Real.pi * (v : ℝ)) ≤
          (1 / (N : ℝ)) / marginalDensity μ σ s := by
        have h1 := div_le_div_of_nonneg_left (by positivity : (0 : ℝ) ≤ 1 / (N : ℝ))
          (hmd_pos s) (hmd_le s)
        rw [div_inv_eq_mul] at h1
        exact h1
      exact Real.log_le_log (by positivity) hratio
    have hint_pdf : Integrable (gaussianPDFReal (μ g) v) := integrable_gaussianPDFReal (μ g) v
    have hint_sq : Integrable (fun s : ℝ => gaussianPDFReal (μ g) v s * (s - μ g) ^ 2) :=
      integrable_sq_mul_gaussianPDFReal (μ g) hv
    have hint_h₀ : Integrable h₀ := by
      have : h₀ = fun s => ((1 / (N : ℝ)) * c₀) * gaussianPDFReal (μ g) v s := by
        ext s; unfold h₀ jointDensity; ring
      rw [this]
      exact hint_pdf.const_mul _
    have hint_h₂ : Integrable h₂ := by
      have : h₂ = fun s =>
          ((1 / (N : ℝ)) * Real.log (Real.sqrt (2 * Real.pi * (v : ℝ)))) *
            gaussianPDFReal (μ g) v s +
          ((1 / (N : ℝ)) / (2 * (v : ℝ))) *
            (gaussianPDFReal (μ g) v s * (s - μ g) ^ 2) := by
        ext s; unfold h₂ jointDensity; ring
      rw [this]
      exact (hint_pdf.const_mul _).add (hint_sq.const_mul _)
    have hint_h₁ : Integrable h₁ := by
      have hmeas_md : Measurable (marginalDensity μ σ) := by
        unfold marginalDensity jointDensity
        exact Finset.measurable_sum Finset.univ fun g' _ =>
          measurable_const.mul (measurable_gaussianPDFReal (μ g') v)
      have hmeas_h₁ : Measurable h₁ := by
        unfold h₁ jointDensity
        exact (measurable_const.mul (measurable_gaussianPDFReal (μ g) v)).mul
          ((measurable_const.div hmeas_md).log)
      refine (hint_h₀.norm.add hint_h₂.norm).mono' hmeas_h₁.aestronglyMeasurable
        (Filter.Eventually.of_forall fun s => ?_)
      simp only [Real.norm_eq_abs, Pi.add_apply]
      rw [abs_le]
      constructor
      · linarith [h_ge s, neg_abs_le (h₀ s), abs_nonneg (h₂ s)]
      · linarith [h_le s, le_abs_self (h₂ s), abs_nonneg (h₀ s)]
    have h_int_h₂ : ∫ s : ℝ, h₂ s =
        (1 / (N : ℝ)) * (Real.log (Real.sqrt (2 * Real.pi * (v : ℝ))) + 1 / 2) := by
      have hrew : h₂ = fun s =>
          ((1 / (N : ℝ)) * Real.log (Real.sqrt (2 * Real.pi * (v : ℝ)))) *
            gaussianPDFReal (μ g) v s +
          ((1 / (N : ℝ)) / (2 * (v : ℝ))) *
            (gaussianPDFReal (μ g) v s * (s - μ g) ^ 2) := by
        ext s; unfold h₂ jointDensity; ring
      rw [hrew, integral_add (hint_pdf.const_mul _) (hint_sq.const_mul _),
        integral_const_mul, integral_const_mul,
        integral_gaussianPDFReal_eq_one (μ g) hv,
        integral_sq_mul_gaussianPDFReal (μ g) hv]
      have hv_pos : (v : ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr hv
      field_simp
    calc
      ∫ s : ℝ, h₁ s ≤ ∫ s : ℝ, h₂ s := integral_mono hint_h₁ hint_h₂ h_le
      _ = (1 / (N : ℝ)) * (Real.log (Real.sqrt (2 * Real.pi * (v : ℝ))) + 1 / 2) := h_int_h₂
  calc
    conditionalEntropyDiff μ σ
        = ∑ g : Fin N, ∫ s : ℝ, jointDensity μ σ g s *
            Real.log ((1 / (N : ℝ)) / marginalDensity μ σ s) := rfl
    _ ≤ ∑ _g : Fin N, (1 / (N : ℝ)) * (Real.log (Real.sqrt (2 * Real.pi * (v : ℝ))) + 1 / 2) :=
        Finset.sum_le_sum fun g _ => hterm g
    _ = (N : ℝ) * ((1 / (N : ℝ)) * (Real.log (Real.sqrt (2 * Real.pi * (v : ℝ))) + 1 / 2)) := by
        simp [Finset.sum_const, nsmul_eq_mul]
    _ = Real.log (Real.sqrt (2 * Real.pi * σ ^ 2)) + 1 / 2 := by
        rw [hv_coe]; field_simp

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_336902.main) := by
  intro hmain
  let μ : Fin 2 → ℝ := fun i => (i : ℝ)
  have hμ : Function.Injective μ := by
    intro i j hij
    exact Fin.ext (Nat.cast_injective (R := ℝ) hij)
  have hpos : 0 < conditionalEntropyDiff μ (1 / 10) :=
    hmain 2 (le_refl 2) μ hμ (1 / 10) (by norm_num)
  have hle : conditionalEntropyDiff μ (1 / 10) ≤
      Real.log (Real.sqrt (2 * Real.pi * (1 / 10 : ℝ) ^ 2)) + 1 / 2 :=
    conditionalEntropyDiff_le (by omega) μ (by norm_num)
  have hneg : Real.log (Real.sqrt (2 * Real.pi * (1 / 10 : ℝ) ^ 2)) + 1 / 2 < 0 := by
    have hpi : Real.pi < 4 := Real.pi_lt_four
    have hexp : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have hprod_pos : 0 < 2 * Real.pi * (1 / 10 : ℝ) ^ 2 * Real.exp 1 := by positivity
    have hprod_lt : 2 * Real.pi * (1 / 10 : ℝ) ^ 2 * Real.exp 1 < 1 := by
      have h1 : 2 * Real.pi * (1 / 10 : ℝ) ^ 2 < 8 / 100 := by linarith
      nlinarith [Real.exp_pos 1]
    have hlog_neg : Real.log (2 * Real.pi * (1 / 10 : ℝ) ^ 2 * Real.exp 1) < 0 :=
      Real.log_neg hprod_pos hprod_lt
    rw [Real.log_mul (by positivity) (Real.exp_ne_zero 1), Real.log_exp] at hlog_neg
    rw [Real.log_sqrt (by positivity)]
    linarith
  linarith
