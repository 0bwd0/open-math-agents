import OMAStatements.S_mo_151101
import Mathlib

open MeasureTheory OMA.S_mo_151101
open scoped Pointwise

theorem OMA.solution : type_of% @OMA.S_mo_151101.main := by
  intro C hC_comp hC_conv h0 hvol R hR hnorm a b f hf_nn hf_int hf_eq
  set A : ℝ := max a 0
  set B : ℝ := max b 0
  set D : ℝ := B * R
  have hA_nn : 0 ≤ A := le_max_right a 0
  have hB_nn : 0 ≤ B := le_max_right b 0
  have hD_nn : 0 ≤ D := mul_nonneg hB_nn hR
  have haA : a ≤ A := le_max_left a 0
  have hbB : b ≤ B := le_max_left b 0
  have hC_meas : MeasurableSet C := hC_comp.measurableSet
  have hC_fin : volume C ≠ ⊤ := by rw [hvol]; exact ENNReal.one_ne_top
  have : IsFiniteMeasure (volume.restrict C) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hC_fin.lt_top⟩
  have hvol_real : volume.real C = 1 := by simp [Measure.real, hvol]
  have hsqrt_int : Integrable (fun x => Real.sqrt (f x)) (volume.restrict C) := by
    refine ((integrable_const (1 : ℝ)).add hf_int.norm).mono'
      (Real.continuous_sqrt.comp_aestronglyMeasurable hf_int.aestronglyMeasurable) ?_
    refine Filter.Eventually.of_forall fun x => ?_
    dsimp only [Pi.add_apply]
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    by_cases hfx : 0 ≤ f x
    · have hsq : 0 ≤ (Real.sqrt (f x) - 1) ^ 2 := sq_nonneg _
      have h2 : Real.sqrt (f x) ^ 2 = f x := Real.sq_sqrt hfx
      have hle : f x ≤ ‖f x‖ := le_abs_self (f x)
      nlinarith
    · rw [Real.sqrt_eq_zero_of_nonpos (le_of_not_ge hfx)]
      positivity
  have hnorm_mul_int : Integrable (fun x => ‖x‖ * f x) (volume.restrict C) := by
    refine (hf_int.norm.const_mul R).mono'
      (continuous_norm.aestronglyMeasurable.mul hf_int.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem hC_meas] with x hx
    rw [norm_mul, norm_norm]
    exact mul_le_mul_of_nonneg_right (hnorm x hx) (norm_nonneg _)
  have hint_lin : ∀ c d : ℝ,
      Integrable (fun x => c * Real.sqrt (f x) + d * ‖x‖ * f x) (volume.restrict C) := by
    intro c d
    have h2 : Integrable (fun x => d * ‖x‖ * f x) (volume.restrict C) := by
      simpa [mul_assoc] using hnorm_mul_int.const_mul d
    exact (hsqrt_int.const_mul c).add h2
  have hstep0 :
      (∫ x in C, a * Real.sqrt (f x) + b * ‖x‖ * f x) ≤
        ∫ x in C, A * Real.sqrt (f x) + B * ‖x‖ * f x := by
    refine integral_mono_ae (hint_lin a b) (hint_lin A B) ?_
    filter_upwards [hf_nn] with x hfx
    have h1 : a * Real.sqrt (f x) ≤ A * Real.sqrt (f x) :=
      mul_le_mul_of_nonneg_right haA (Real.sqrt_nonneg _)
    have h2 : b * ‖x‖ * f x ≤ B * ‖x‖ * f x := by
      rw [mul_assoc, mul_assoc]
      exact mul_le_mul_of_nonneg_right hbB (mul_nonneg (norm_nonneg _) hfx)
    linarith
  refine hstep0.trans ?_
  by_cases hA0 : A = 0
  · rw [hA0]
    have hrhs : (0 : ℝ) + D - 0 * D / (8 * (0 + D)) = D := by ring
    rw [hrhs]
    calc
      (∫ x in C, 0 * Real.sqrt (f x) + B * ‖x‖ * f x)
          ≤ ∫ x in C, D * f x := by
            refine integral_mono_ae (hint_lin 0 B) (hf_int.const_mul D) ?_
            filter_upwards [ae_restrict_mem hC_meas, hf_nn] with x hx hfx
            simp only [zero_mul, zero_add, D]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (hnorm x hx) hB_nn) hfx
      _ = D * ∫ x in C, f x := integral_const_mul D f
      _ = D := by rw [hf_eq, mul_one]
  by_cases hD0 : D = 0
  · rw [hD0]
    have hrhs : A + 0 - A * 0 / (8 * (A + 0)) = A := by ring
    rw [hrhs]
    have hBR : B = 0 ∨ R = 0 := mul_eq_zero.mp hD0
    have hBx0 : ∀ x ∈ C, B * ‖x‖ = 0 := by
      intro x hx
      rcases hBR with hB0 | hR0
      · simp [hB0]
      · have : ‖x‖ = 0 := le_antisymm (by simpa [hR0] using hnorm x hx) (norm_nonneg x)
        simp [this]
    have hint_rhs : Integrable (fun x => A / 2 + (A / 2) * f x) (volume.restrict C) :=
      (integrable_const (A / 2)).add (hf_int.const_mul (A / 2))
    calc
      (∫ x in C, A * Real.sqrt (f x) + B * ‖x‖ * f x)
          ≤ ∫ x in C, (A / 2 + (A / 2) * f x) := by
            refine integral_mono_ae (hint_lin A B) hint_rhs ?_
            filter_upwards [ae_restrict_mem hC_meas, hf_nn] with x hx hfx
            rw [hBx0 x hx, zero_mul, add_zero]
            have hsq : 0 ≤ (Real.sqrt (f x) - 1) ^ 2 := sq_nonneg _
            have h2 : Real.sqrt (f x) ^ 2 = f x := Real.sq_sqrt hfx
            have hle : Real.sqrt (f x) ≤ (1 + f x) / 2 := by nlinarith
            have := mul_le_mul_of_nonneg_left hle hA_nn
            linarith
      _ = (∫ _ in C, (A / 2 : ℝ)) + ∫ x in C, (A / 2) * f x :=
            integral_add (integrable_const _) (hf_int.const_mul _)
      _ = A / 2 * volume.real C + A / 2 * ∫ x in C, f x := by
            rw [setIntegral_const, smul_eq_mul, mul_comm (volume.real C), integral_const_mul]
      _ = A := by rw [hvol_real, hf_eq]; ring
  have hA_pos : 0 < A := lt_of_le_of_ne hA_nn (Ne.symm hA0)
  have hD_pos : 0 < D := lt_of_le_of_ne hD_nn (Ne.symm hD0)
  set C₁ : Set Plane := (1 / 2 : ℝ) • C
  have hC₁_sub : C₁ ⊆ C := by
    rintro x ⟨y, hy, rfl⟩
    have hmem := hC_conv hy h0 (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
    simpa using hmem
  have hC₁_comp : IsCompact C₁ := hC_comp.image (continuous_const_smul (1 / 2 : ℝ))
  have hC₁_meas : MeasurableSet C₁ := hC₁_comp.measurableSet
  have hC₂_meas : MeasurableSet (C \ C₁) := hC_meas.diff hC₁_meas
  have hvol_C₁ : volume C₁ = ENNReal.ofReal (1 / 4) := by
    rw [show C₁ = (1 / 2 : ℝ) • C from rfl, Measure.addHaar_smul, hvol, mul_one]
    have hdim : Module.finrank ℝ Plane = 2 := finrank_euclideanSpace_fin
    rw [hdim]
    norm_num
  have hvol_C₁_real : volume.real C₁ = 1 / 4 := by
    rw [Measure.real, hvol_C₁, ENNReal.toReal_ofReal (by norm_num)]
  have hvol_C₂_real : volume.real (C \ C₁) = 3 / 4 := by
    have hadd : volume C = volume C₁ + volume (C \ C₁) := by
      rw [← measure_union disjoint_sdiff_self_right hC₂_meas, Set.union_sdiff_cancel hC₁_sub]
    have hC₁_fin : volume C₁ ≠ ⊤ := by rw [hvol_C₁]; exact ENNReal.ofReal_ne_top
    have hC₂_fin : volume (C \ C₁) ≠ ⊤ :=
      ne_top_of_le_ne_top hC_fin (measure_mono Set.sdiff_subset)
    have hreal : volume.real C = volume.real C₁ + volume.real (C \ C₁) := by
      simp only [Measure.real, hadd, ENNReal.toReal_add hC₁_fin hC₂_fin]
    linarith
  have hnorm_C₁ : ∀ x ∈ C₁, ‖x‖ ≤ R / 2 := by
    rintro x ⟨y, hy, rfl⟩
    rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    linarith [hnorm y hy]
  set lam : ℝ := D + A / 2
  set c₁ : ℝ := A ^ 2 / (2 * (A + D))
  set c₂ : ℝ := A / 2
  set g₁ : Plane → ℝ := C₁.indicator (fun _ => c₁)
  set g₂ : Plane → ℝ := (C \ C₁).indicator (fun _ => c₂)
  have hg₁_int : Integrable g₁ (volume.restrict C) := (integrable_const c₁).indicator hC₁_meas
  have hg₂_int : Integrable g₂ (volume.restrict C) := (integrable_const c₂).indicator hC₂_meas
  have hg_int : Integrable (fun x => lam * f x + g₁ x + g₂ x) (volume.restrict C) :=
    ((hf_int.const_mul lam).add hg₁_int).add hg₂_int
  have hpt :
      ∀ᵐ x ∂volume.restrict C,
        A * Real.sqrt (f x) + B * ‖x‖ * f x ≤ lam * f x + g₁ x + g₂ x := by
    filter_upwards [ae_restrict_mem hC_meas, hf_nn] with x hx hfx
    set μ : ℝ := lam - B * ‖x‖
    have hBx_le_D : B * ‖x‖ ≤ D := mul_le_mul_of_nonneg_left (hnorm x hx) hB_nn
    have hμ_ge : A / 2 ≤ μ := by
      simp only [μ, lam]
      linarith
    have hμ_pos : 0 < μ := by linarith
    have hsq_ineq : A * Real.sqrt (f x) ≤ μ * f x + A ^ 2 / (4 * μ) := by
      have hsq : 0 ≤ (2 * μ * Real.sqrt (f x) - A) ^ 2 := sq_nonneg _
      have h2 : Real.sqrt (f x) ^ 2 = f x := Real.sq_sqrt hfx
      have h4μ : 0 < 4 * μ := by linarith
      have hrewrite :
          μ * f x + A ^ 2 / (4 * μ) - A * Real.sqrt (f x) =
            (2 * μ * Real.sqrt (f x) - A) ^ 2 / (4 * μ) := by
        field_simp
        nlinarith
      linarith [div_nonneg hsq h4μ.le]
    have hmain : A * Real.sqrt (f x) + B * ‖x‖ * f x ≤ lam * f x + A ^ 2 / (4 * μ) := by
      have hμ_eq : μ + B * ‖x‖ = lam := by simp only [μ]; ring
      nlinarith
    by_cases hx₁ : x ∈ C₁
    · have hx₂ : x ∉ C \ C₁ := fun h => h.2 hx₁
      have hgval : g₁ x + g₂ x = c₁ := by
        simp [g₁, g₂, Set.indicator_of_mem hx₁, Set.indicator_of_notMem hx₂]
      have hBx_half : B * ‖x‖ ≤ D / 2 := by
        have := mul_le_mul_of_nonneg_left (hnorm_C₁ x hx₁) hB_nn
        linarith
      have h4μ_ge : 2 * (A + D) ≤ 4 * μ := by
        simp only [μ, lam]
        linarith
      have hdiv_le : A ^ 2 / (4 * μ) ≤ c₁ := by
        simpa [c₁] using div_le_div_of_nonneg_left (sq_nonneg A) (by positivity : 0 < 2 * (A + D)) h4μ_ge
      linarith
    · have hx₂ : x ∈ C \ C₁ := ⟨hx, hx₁⟩
      have hgval : g₁ x + g₂ x = c₂ := by
        simp [g₁, g₂, Set.indicator_of_notMem hx₁, Set.indicator_of_mem hx₂]
      have h4μ_ge : 2 * A ≤ 4 * μ := by linarith
      have hdiv_le : A ^ 2 / (4 * μ) ≤ c₂ := by
        have h1 : A ^ 2 / (4 * μ) ≤ A ^ 2 / (2 * A) :=
          div_le_div_of_nonneg_left (sq_nonneg A) (by positivity : 0 < 2 * A) h4μ_ge
        have h2 : A ^ 2 / (2 * A) = c₂ := by
          simp only [c₂]
          field_simp
        linarith
      linarith
  have hint_g₁ : (∫ x in C, g₁ x) = (1 / 4 : ℝ) * c₁ := by
    simp only [g₁]
    rw [integral_indicator hC₁_meas, Measure.restrict_restrict hC₁_meas,
      Set.inter_eq_left.mpr hC₁_sub, setIntegral_const, smul_eq_mul, hvol_C₁_real]
  have hint_g₂ : (∫ x in C, g₂ x) = (3 / 4 : ℝ) * c₂ := by
    simp only [g₂]
    rw [integral_indicator hC₂_meas, Measure.restrict_restrict hC₂_meas,
      Set.inter_eq_left.mpr Set.sdiff_subset, setIntegral_const, smul_eq_mul, hvol_C₂_real]
  calc
    (∫ x in C, A * Real.sqrt (f x) + B * ‖x‖ * f x)
        ≤ ∫ x in C, (lam * f x + g₁ x + g₂ x) :=
          integral_mono_ae (hint_lin A B) hg_int hpt
    _ = (∫ x in C, (lam * f x + g₁ x)) + ∫ x in C, g₂ x :=
          integral_add ((hf_int.const_mul lam).add hg₁_int) hg₂_int
    _ = (∫ x in C, lam * f x) + (∫ x in C, g₁ x) + ∫ x in C, g₂ x := by
          rw [integral_add (hf_int.const_mul lam) hg₁_int]
    _ = lam + (1 / 4 : ℝ) * c₁ + (3 / 4 : ℝ) * c₂ := by
          rw [integral_const_mul, hf_eq, mul_one, hint_g₁, hint_g₂]
    _ = A + D - A * D / (8 * (A + D)) := by
          have hAD : A + D ≠ 0 := by linarith
          simp only [lam, c₁, c₂]
          field_simp
          ring
