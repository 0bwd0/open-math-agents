import OMAStatements.S_mo_135769
import Mathlib

open MeasureTheory
open scoped ENNReal Topology

namespace MO135769Aux

variable {𝕜 : Type*} [RCLike 𝕜]

/-- The (conjugate) phase of a scalar: `z * sgn z = ‖z‖`. -/
noncomputable def sgn (z : 𝕜) : 𝕜 := (starRingEnd 𝕜 z) * ((‖z‖⁻¹ : ℝ) : 𝕜)

lemma norm_sgn_le (z : 𝕜) : ‖sgn z‖ ≤ 1 := by
  unfold sgn
  rw [norm_mul, RCLike.norm_conj, RCLike.norm_ofReal, abs_inv, abs_norm]
  rcases eq_or_ne ‖z‖ 0 with h | h
  · simp [h]
  · rw [mul_inv_cancel₀ h]

lemma mul_sgn (z : 𝕜) : z * sgn z = ((‖z‖ : ℝ) : 𝕜) := by
  unfold sgn
  rcases eq_or_ne z 0 with h | h
  · simp [h]
  have hn : ((‖z‖ : ℝ) : 𝕜) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr h
  rw [← mul_assoc, RCLike.mul_conj, RCLike.ofReal_inv]
  field_simp

lemma measurable_sgn : Measurable (sgn : 𝕜 → 𝕜) := by
  unfold sgn
  have h1 : Measurable (fun z : 𝕜 => ‖z‖⁻¹) := measurable_norm.inv
  exact (RCLike.continuous_conj.measurable).mul (RCLike.continuous_ofReal.measurable.comp h1)

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

lemma norming (u : ℕ → Lp 𝕜 1 μ) (hu : DenseRange u) {g : α → 𝕜} (hg : Integrable g μ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ n, ∫ y, ‖g y‖ ∂μ ≤ ‖∫ y, g y * sgn ((u n : α → 𝕜) y) ∂μ‖ + 2 * ε := by
  obtain ⟨n, hn⟩ := hu.exists_dist_lt (hg.toL1 g) hε
  refine ⟨n, ?_⟩
  set h : α → 𝕜 := fun y => (u n : α → 𝕜) y with hh_def
  have hhi : Integrable h μ := L1.integrable_coeFn (u n)
  have hd : Integrable (fun y => g y - h y) μ := hg.sub hhi
  have hgh : ∫ y, ‖g y - h y‖ ∂μ < ε := by
    have e1 : ENNReal.ofReal (∫ y, ‖g y - h y‖ ∂μ) = ENNReal.ofReal ‖hg.toL1 g - u n‖ := by
      rw [ofReal_integral_norm_eq_lintegral_enorm hd, L1.ofReal_norm_sub_eq_lintegral]
      apply lintegral_congr_ae
      filter_upwards [hg.coeFn_toL1] with y hy
      rw [hy]
    rw [ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun _ => norm_nonneg _)
      (norm_nonneg _)] at e1
    rw [e1, ← dist_eq_norm]
    exact hn
  have hs : AEStronglyMeasurable (fun y => sgn (h y)) μ :=
    (measurable_sgn.comp_aemeasurable hhi.aemeasurable).aestronglyMeasurable
  have hsb : ∀ᵐ y ∂μ, ‖sgn (h y)‖ ≤ 1 := Filter.Eventually.of_forall fun y => norm_sgn_le _
  have i2 : Integrable (fun y => h y * sgn (h y)) μ := hhi.mul_bdd hs hsb
  have i3 : Integrable (fun y => (g y - h y) * sgn (h y)) μ := hd.mul_bdd hs hsb
  have key1 : ∫ y, h y * sgn (h y) ∂μ = ((∫ y, ‖h y‖ ∂μ : ℝ) : 𝕜) := by
    simp_rw [mul_sgn]
    exact integral_ofReal
  have key2 : ‖∫ y, (g y - h y) * sgn (h y) ∂μ‖ ≤ ∫ y, ‖g y - h y‖ ∂μ := by
    refine (norm_integral_le_integral_norm _).trans (integral_mono_of_nonneg
      (Filter.Eventually.of_forall fun _ => norm_nonneg _) hd.norm ?_)
    filter_upwards with y
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (norm_sgn_le _)
  have split : ∫ y, g y * sgn (h y) ∂μ =
      ∫ y, h y * sgn (h y) ∂μ + ∫ y, (g y - h y) * sgn (h y) ∂μ := by
    rw [← integral_add i2 i3]
    congr 1
    ext y
    ring
  have key3 : ∫ y, ‖g y‖ ∂μ ≤ ∫ y, ‖h y‖ ∂μ + ∫ y, ‖g y - h y‖ ∂μ := by
    rw [← integral_add hhi.norm hd.norm]
    refine integral_mono hg.norm (hhi.norm.add hd.norm) fun y => ?_
    calc ‖g y‖ = ‖h y + (g y - h y)‖ := by congr 1; abel
      _ ≤ _ := norm_add_le _ _
  have key4 : ∫ y, ‖h y‖ ∂μ = ‖∫ y, h y * sgn (h y) ∂μ‖ := by
    rw [key1, RCLike.norm_ofReal, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
  have key5 : ‖∫ y, h y * sgn (h y) ∂μ‖ ≤
      ‖∫ y, g y * sgn (h y) ∂μ‖ + ∫ y, ‖g y - h y‖ ∂μ := by
    rw [split]
    calc ‖∫ y, h y * sgn (h y) ∂μ‖
        = ‖(∫ y, h y * sgn (h y) ∂μ + ∫ y, (g y - h y) * sgn (h y) ∂μ)
            - ∫ y, (g y - h y) * sgn (h y) ∂μ‖ := by congr 1; abel
      _ ≤ _ := (norm_sub_le _ _).trans (by linarith [key2])
  linarith

end MO135769Aux

open MO135769Aux in
theorem OMA.solution : type_of% @OMA.S_mo_135769.main := by
  intro d 𝕜 _ K T hK hT
  have : Fact ((1 : ℝ≥0∞) ≠ ∞) := ⟨ENNReal.one_ne_top⟩
  obtain ⟨u, hu⟩ := TopologicalSpace.exists_dense_seq
    (Lp 𝕜 1 (volume : Measure (Fin d → ℝ)))
  have hs : ∀ n, AEStronglyMeasurable (fun y => sgn ((u n : (Fin d → ℝ) → 𝕜) y))
      (volume : Measure (Fin d → ℝ)) := fun n =>
    (measurable_sgn.comp_aemeasurable
      (Lp.aestronglyMeasurable (u n)).aemeasurable).aestronglyMeasurable
  have hb : ∀ n, ∀ᵐ y ∂(volume : Measure (Fin d → ℝ)),
      ‖sgn ((u n : (Fin d → ℝ) → 𝕜) y)‖ ≤ 1 := fun n =>
    Filter.Eventually.of_forall fun _ => norm_sgn_le _
  let F : ℕ → Lp 𝕜 ∞ (volume : Measure (Fin d → ℝ)) := fun n =>
    (memLp_top_of_bound (hs n) 1 (hb n)).toLp _
  have hF : ∀ n, (F n : (Fin d → ℝ) → 𝕜) =ᵐ[volume]
      fun y => sgn ((u n : (Fin d → ℝ) → 𝕜) y) := fun n => MemLp.coeFn_toLp _
  have hFn : ∀ n, ‖F n‖ ≤ 1 := by
    intro n
    rw [Lp.norm_def, eLpNorm_exponent_top]
    have h1 : eLpNormEssSup (F n : (Fin d → ℝ) → 𝕜) volume ≤ ENNReal.ofReal 1 := by
      apply eLpNormEssSup_le_of_ae_bound
      filter_upwards [hF n, hb n] with y h1 h2
      rw [h1]
      exact h2
    have h2 := ENNReal.toReal_mono ENNReal.ofReal_ne_top h1
    simpa using h2
  let one : Lp 𝕜 ∞ (volume : Measure (Fin d → ℝ)) := (memLp_top_const (1 : 𝕜)).toLp _
  have hone : (one : (Fin d → ℝ) → 𝕜) =ᵐ[volume] fun _ => 1 := MemLp.coeFn_toLp _
  have hpt : ∀ f : Lp 𝕜 ∞ (volume : Measure (Fin d → ℝ)),
      ∀ᵐ x ∂(volume : Measure (Fin d → ℝ)), ‖(f : (Fin d → ℝ) → 𝕜) x‖ ≤ ‖f‖ := by
    intro f
    filter_upwards [ae_le_eLpNormEssSup (f := (f : (Fin d → ℝ) → 𝕜))
      (μ := (volume : Measure (Fin d → ℝ)))] with x hx
    rw [Lp.norm_def, eLpNorm_exponent_top]
    have hfin : eLpNormEssSup (f : (Fin d → ℝ) → 𝕜) volume ≠ ∞ := by
      rw [← eLpNorm_exponent_top]
      exact Lp.eLpNorm_ne_top f
    rw [← ofReal_norm] at hx
    exact (ENNReal.ofReal_le_iff_le_toReal hfin).1 hx
  have h1 := hT one
  have h2 : ∀ᵐ x ∂(volume : Measure (Fin d → ℝ)), ∀ n,
      Integrable (fun y => K (x, y) * (F n : (Fin d → ℝ) → 𝕜) y) volume ∧
      (T (F n)) x = ∫ y, K (x, y) * (F n : (Fin d → ℝ) → 𝕜) y :=
    ae_all_iff.2 fun n => hT (F n)
  have h3 : ∀ᵐ x ∂(volume : Measure (Fin d → ℝ)), ∀ n,
      ‖(T (F n) : (Fin d → ℝ) → 𝕜) x‖ ≤ ‖T‖ := by
    refine ae_all_iff.2 fun n => ?_
    filter_upwards [hpt (T (F n))] with x hx
    exact hx.trans ((T.le_opNorm _).trans (mul_le_of_le_one_right (norm_nonneg _) (hFn n)))
  filter_upwards [h1, h2, h3] with x hx1 hx2 hx3
  have hg : Integrable (fun y => K (x, y)) (volume : Measure (Fin d → ℝ)) := by
    refine hx1.1.congr ?_
    filter_upwards [hone] with y hy
    rw [hy, mul_one]
  rw [← ofReal_integral_norm_eq_lintegral_enorm hg]
  refine ENNReal.ofReal_le_ofReal ?_
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨n, hn⟩ := norming u hu hg (half_pos hε)
  have e : ∫ y, K (x, y) * sgn ((u n : (Fin d → ℝ) → 𝕜) y) =
      (T (F n) : (Fin d → ℝ) → 𝕜) x := by
    rw [(hx2 n).2]
    refine integral_congr_ae ?_
    filter_upwards [hF n] with y hy
    rw [hy]
  rw [e] at hn
  linarith [hx3 n]
