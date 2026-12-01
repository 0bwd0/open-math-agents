import OMAStatements.S_mo_437064
import Mathlib

open MeasureTheory hiding convolution
open ProbabilityTheory Filter Topology OMA.S_mo_437064

theorem OMA.solution : type_of% @OMA.S_mo_437064.main := by
  intro m v hm hv
  have hvr : 0 < (v : ℝ) := hv
  have hmr : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  let g := fun t : ℝ => Real.exp (-(v : ℝ)⁻¹ * t^2)
  let F := cdf (gaussianReal 0 v)
  let f := fun d t : ℝ => g t * F (t+d/2) ^ (m-1)
  have formula (d : ℝ) : convolution m v d = prefactor m v d * ∫ t : ℝ, f d t := by
    unfold convolution
    rw [← integral_add_right_eq_self (f d) (d/2), ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [] with x
    have he : Real.exp (-x^2/(2*v)) * Real.exp (-(x+d)^2/(2*v)) =
        Real.exp (-d^2/(4*v)) * Real.exp (-(v:ℝ)⁻¹ * (x+d/2)^2) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      field_simp
      ring
    dsimp [maximumDensity, prefactor, f, g, F, gaussianPDFReal]
    simp only [sub_zero, show x + d / 2 + d / 2 = x + d by ring]
    linear_combination (m : ℝ) * (Real.sqrt (2 * Real.pi * (v:ℝ)))⁻¹ ^ 2 * F (x+d) ^ (m-1) * he
  refine ⟨formula, ?_⟩
  have hg : Integrable g := integrable_exp_neg_mul_sq (inv_pos.mpr hvr)
  have hlim : Tendsto (fun d : ℝ => ∫ t : ℝ, f d t) atTop (𝓝 (∫ t : ℝ, g t)) := by
    apply tendsto_integral_filter_of_dominated_convergence g _ _ hg
    · filter_upwards [] with t
      have ht : Tendsto (fun d : ℝ => t+d/2) atTop atTop := tendsto_const_nhds.add_atTop (tendsto_id.atTop_div_const (by norm_num))
      have hp := ((tendsto_cdf_atTop (gaussianReal 0 v)).comp ht).pow (m-1)
      simpa [f, F] using hp.const_mul (g t)
    · filter_upwards [] with d
      have hF : Measurable (fun t : ℝ => F (t+d/2)) := F.mono.measurable.comp (measurable_id.add_const _)
      have hgm : Measurable g := by dsimp [g]; fun_prop
      exact (hgm.mul (hF.pow_const _)).aestronglyMeasurable
    · filter_upwards [] with d
      filter_upwards [] with t
      have h0 : 0 ≤ F (t+d/2) := cdf_nonneg _ _
      have h1 : F (t+d/2) ≤ 1 := cdf_le_one _ _
      have hgt : 0 ≤ g t := (Real.exp_pos _).le
      dsimp only [f]
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hgt (pow_nonneg h0 _))]
      exact mul_le_of_le_one_right hgt (pow_le_one₀ h0 h1)
  have hi : (∫ t : ℝ, g t) = Real.sqrt (Real.pi * v) := by simpa [g, div_inv_eq_mul] using integral_gaussian (v:ℝ)⁻¹
  rw [hi] at hlim
  have hs : 0 < Real.sqrt (Real.pi * v) := by positivity
  have hh := hlim.div_const (Real.sqrt (Real.pi * v))
  rw [div_self hs.ne'] at hh
  apply hh.congr'
  filter_upwards [] with d
  rw [formula]
  have hp : 0 < prefactor m v d := by unfold prefactor; positivity
  field_simp
