import OMAStatements.S_mo_14658
import Mathlib

open MeasureTheory ProbabilityTheory

theorem OMA.aux_memX_mo_14658 (μ : Measure (ℝ × ℝ)) [IsGaussian μ] :
    MemLp (Prod.fst : ℝ × ℝ → ℝ) 2 μ := by
  have := IsGaussian.memLp_dual μ (ContinuousLinearMap.fst ℝ ℝ ℝ) 2 (by simp)
  simpa using this

theorem OMA.aux_memY_mo_14658 (μ : Measure (ℝ × ℝ)) [IsGaussian μ] :
    MemLp (Prod.snd : ℝ × ℝ → ℝ) 2 μ := by
  have := IsGaussian.memLp_dual μ (ContinuousLinearMap.snd ℝ ℝ ℝ) 2 (by simp)
  simpa using this

theorem OMA.aux_var_mo_14658 (μ : Measure (ℝ × ℝ)) [IsGaussian μ] (s t : ℝ) :
    Var[fun p : ℝ × ℝ => s * p.1 + t * p.2; μ] =
      s ^ 2 * Var[Prod.fst; μ] + 2 * s * t * cov[Prod.fst, Prod.snd; μ]
        + t ^ 2 * Var[Prod.snd; μ] := by
  have hX := OMA.aux_memX_mo_14658 μ
  have hY := OMA.aux_memY_mo_14658 μ
  have e : (fun p : ℝ × ℝ => s * p.1 + t * p.2) = (fun p => s * p.1) + (fun p => t * p.2) := rfl
  rw [e, variance_add (hX.const_mul s) (hY.const_mul t)]
  rw [← covariance_self (hX.const_mul s).aemeasurable,
    ← covariance_self (hY.const_mul t).aemeasurable,
    ← covariance_self hX.aemeasurable, ← covariance_self hY.aemeasurable]
  rw [covariance_const_mul_left, covariance_const_mul_right, covariance_const_mul_left,
    covariance_const_mul_right, covariance_const_mul_left, covariance_const_mul_right]
  ring

theorem OMA.aux_mean_mo_14658 (μ : Measure (ℝ × ℝ)) [IsGaussian μ] (s t : ℝ) :
    ∫ p, s * p.1 + t * p.2 ∂μ = s * ∫ p, p.1 ∂μ + t * ∫ p, p.2 ∂μ := by
  have hX := (OMA.aux_memX_mo_14658 μ).integrable (by norm_num)
  have hY := (OMA.aux_memY_mo_14658 μ).integrable (by norm_num)
  rw [integral_add (hX.const_mul s) (hY.const_mul t), integral_const_mul, integral_const_mul]

theorem OMA.solution : type_of% @OMA.S_mo_14658.main := by
  intro μ ν _ _ a b ha hb h1 h2 h3
  have mX : ∫ p, p.1 ∂μ = ∫ p, p.1 ∂ν := by
    have hμ := integral_map (μ := μ) (f := fun x : ℝ => x) measurable_fst.aemeasurable
      aestronglyMeasurable_id
    have hν := integral_map (μ := ν) (f := fun x : ℝ => x) measurable_fst.aemeasurable
      aestronglyMeasurable_id
    rw [← hμ, ← hν, h1]
  have mY : ∫ p, p.2 ∂μ = ∫ p, p.2 ∂ν := by
    have hμ := integral_map (μ := μ) (f := fun x : ℝ => x) measurable_snd.aemeasurable
      aestronglyMeasurable_id
    have hν := integral_map (μ := ν) (f := fun x : ℝ => x) measurable_snd.aemeasurable
      aestronglyMeasurable_id
    rw [← hμ, ← hν, h2]
  have hvar : ∀ (g : ℝ × ℝ → ℝ), Measurable g → μ.map g = ν.map g → Var[g; μ] = Var[g; ν] := by
    intro g hg hmap
    have hμ := variance_map (X := id) (μ := μ) aemeasurable_id hg.aemeasurable
    have hν := variance_map (X := id) (μ := ν) aemeasurable_id hg.aemeasurable
    simp only [Function.id_comp] at hμ hν
    rw [← hμ, ← hν, hmap]
  have vX := hvar Prod.fst measurable_fst h1
  have vY := hvar Prod.snd measurable_snd h2
  have vab := hvar _ (by fun_prop) h3
  rw [OMA.aux_var_mo_14658, OMA.aux_var_mo_14658, vX, vY] at vab
  have hcov : cov[Prod.fst, Prod.snd; μ] = cov[Prod.fst, Prod.snd; ν] := by
    have h2ab : 2 * a * b ≠ 0 := by positivity
    apply mul_left_cancel₀ h2ab
    linarith
  apply Measure.ext_of_charFunDual
  funext L
  have hL : (⇑L : ℝ × ℝ → ℝ) = fun p => L (1, 0) * p.1 + L (0, 1) * p.2 := by
    funext p
    have : p = p.1 • ((1 : ℝ), (0 : ℝ)) + p.2 • ((0 : ℝ), (1 : ℝ)) := by
      ext <;> simp
    conv_lhs => rw [this]
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    ring
  rw [charFunDual_eq_charFun_map_one, charFunDual_eq_charFun_map_one,
    IsGaussian.map_eq_gaussianReal L, IsGaussian.map_eq_gaussianReal L, hL,
    OMA.aux_mean_mo_14658, OMA.aux_mean_mo_14658, OMA.aux_var_mo_14658, OMA.aux_var_mo_14658,
    mX, mY, vX, vY, hcov]
