import OMAStatements.S_mo_451877
import Mathlib

open MeasureTheory OMA.S_mo_451877
open scoped Topology

private lemma hasGradientAt_log {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {f : E → ℝ} {g x : E} (hf : HasGradientAt f g x) (hfx : f x ≠ 0) :
    HasGradientAt (fun z => Real.log (f z)) ((f x)⁻¹ • g) x := by
  rw [hasGradientAt_iff_hasFDerivAt] at hf ⊢
  have hlog := hf.log hfx
  simpa [map_smul] using hlog

private lemma gradient_log_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {f : E → ℝ} {x : E} (hf : DifferentiableAt ℝ f x) (hfx : f x ≠ 0) :
    gradient (fun z => Real.log (f z)) x = (f x)⁻¹ • gradient f x :=
  (hasGradientAt_log hf.hasGradientAt hfx).gradient

theorem OMA.solution : type_of% @OMA.S_mo_451877.main := by
  intro α E _ _ _ _ μ _ p x s bound hs hp_pos hp_meas hp_int hp_diff hgrad_meas hbound_int
    hbound_le
  have hx : x ∈ s := mem_of_mem_nhds hs
  have hpt_pos : 0 < marginalDensity μ p x := by
    unfold marginalDensity
    rw [MeasureTheory.integral_pos_iff_support_of_nonneg
      (fun x₀ => le_of_lt (hp_pos x hx x₀)) hp_int]
    have hsupp : Function.support (p x) = Set.univ :=
      Set.eq_univ_of_forall fun x₀ => ne_of_gt (hp_pos x hx x₀)
    rw [hsupp, measure_univ]
    norm_num
  have hpt_ne : marginalDensity μ p x ≠ 0 := ne_of_gt hpt_pos
  let F' : E → α → StrongDual ℝ E :=
    fun y x₀ => InnerProductSpace.toDual ℝ E (gradient (fun z => p z x₀) y)
  have hmd_fderiv :
      HasFDerivAt (marginalDensity μ p) (∫ x₀, F' x x₀ ∂μ) x := by
    refine hasFDerivAt_integral_of_dominated_of_fderiv_le hs ?_ hp_int ?_ ?_ hbound_int ?_
    · exact Filter.Eventually.mono hs fun y hy => (hp_meas y hy).aestronglyMeasurable
    · exact (InnerProductSpace.toDual ℝ E).continuous.comp_aestronglyMeasurable hgrad_meas
    · exact hbound_le.mono fun x₀ hx₀ y hy => by
        change ‖InnerProductSpace.toDual ℝ E (gradient (fun z => p z x₀) y)‖ ≤ bound x₀
        rw [LinearIsometryEquiv.norm_map]
        exact hx₀ y hy
    · exact Filter.Eventually.of_forall fun x₀ y hy =>
        hasGradientAt_iff_hasFDerivAt.mp (hp_diff x₀ y hy).hasGradientAt
  have hcomm :
      ∫ x₀, F' x x₀ ∂μ =
        InnerProductSpace.toDual ℝ E (∫ x₀, gradient (fun z => p z x₀) x ∂μ) :=
    (InnerProductSpace.toDual ℝ E).toLinearIsometry.integral_comp_comm
      (μ := μ) (fun x₀ => gradient (fun z => p z x₀) x)
  have hmd_grad :
      HasGradientAt (marginalDensity μ p) (∫ x₀, gradient (fun z => p z x₀) x ∂μ) x := by
    rw [hasGradientAt_iff_hasFDerivAt, ← hcomm]
    exact hmd_fderiv
  have hrhs :
      gradient (fun z => Real.log (marginalDensity μ p z)) x =
        (marginalDensity μ p x)⁻¹ • ∫ x₀, gradient (fun z => p z x₀) x ∂μ :=
    (hasGradientAt_log hmd_grad hpt_ne).gradient
  rw [hrhs]
  unfold posteriorMeasure
  have hdens_meas : Measurable (fun x₀ => ENNReal.ofReal (p x x₀ / marginalDensity μ p x)) :=
    ((hp_meas x hx).div_const (marginalDensity μ p x)).ennreal_ofReal
  have hdens_lt : ∀ᵐ x₀ ∂μ, ENNReal.ofReal (p x x₀ / marginalDensity μ p x) < ⊤ :=
    Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  rw [integral_withDensity_eq_integral_toReal_smul hdens_meas hdens_lt]
  have hint_eq :
      (fun x₀ =>
        (ENNReal.ofReal (p x x₀ / marginalDensity μ p x)).toReal •
          gradient (fun z => Real.log (p z x₀)) x) =
      (fun x₀ =>
        (marginalDensity μ p x)⁻¹ • gradient (fun z => p z x₀) x) := by
    funext x₀
    have hpx₀ : 0 < p x x₀ := hp_pos x hx x₀
    rw [ENNReal.toReal_ofReal (div_nonneg (le_of_lt hpx₀) (le_of_lt hpt_pos))]
    rw [gradient_log_eq (hp_diff x₀ x hx) (ne_of_gt hpx₀)]
    rw [smul_smul]
    congr 1
    have hpx₀_ne : p x x₀ ≠ 0 := ne_of_gt hpx₀
    field_simp [hpx₀_ne, hpt_ne]
  rw [hint_eq, MeasureTheory.integral_smul]
