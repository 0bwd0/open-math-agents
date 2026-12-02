import OMAStatements.S_mo_482613
import Mathlib

namespace OMA.W238

open MeasureTheory SchwartzMap
open scoped FourierTransform

abbrev E2 := EuclideanSpace ℝ (Fin 2)

noncomputable def lin : ℝ →L[ℝ] E2 :=
  (ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.single 0 1)

noncomputable def gl (s : ℝ) : E2 := lin s + EuclideanSpace.single 1 (-1)

lemma gl_apply0 (s : ℝ) : gl s 0 = s := by simp [gl, lin]
lemma gl_apply1 (s : ℝ) : gl s 1 = -1 := by simp [gl, lin]

lemma gl_temp : gl.HasTemperateGrowth :=
  lin.hasTemperateGrowth.add (Function.HasTemperateGrowth.const _)

lemma gl_upper : ∃ (k : ℕ) (C : ℝ), ∀ x, ‖x‖ ≤ C * (1 + ‖gl x‖) ^ k := by
  refine ⟨1, 1, fun x => ?_⟩
  have := PiLp.norm_apply_le (gl x) 0
  rw [gl_apply0] at this
  simp only [pow_one, one_mul]
  linarith [norm_nonneg (gl x)]

noncomputable def bump : ContDiffBump (-2 : ℝ) := ⟨1/2, 1, by norm_num, by norm_num⟩

noncomputable def W0 : 𝓢(ℝ, ℂ) :=
  HasCompactSupport.toSchwartzMap (f := fun y : ℝ => ((bump y : ℝ) : ℂ))
    (bump.hasCompactSupport.comp_left Complex.ofReal_zero)
    (Complex.ofRealCLM.contDiff.comp bump.contDiff)

lemma W0_apply (y : ℝ) : W0 y = ((bump y : ℝ) : ℂ) := rfl

lemma W0_pos (y : ℝ) (hy : 0 < y) : W0 y = 0 := by
  rw [W0_apply, bump.zero_of_le_dist]
  · simp
  · show (1:ℝ) ≤ dist y (-2)
    rw [Real.dist_eq, abs_of_pos (by linarith)]
    linarith

lemma W0_ne : W0 (-2) ≠ 0 := by
  rw [W0_apply, bump.one_of_mem_closedBall (Metric.mem_closedBall_self (by norm_num [bump]))]
  simp

noncomputable def hh : 𝓢(ℝ, ℂ) := 𝓕 W0

noncomputable def S : 𝓢'(E2, ℂ) :=
  PointwiseConvergenceCLM.precomp ℂ (compCLM ℂ gl_temp gl_upper) (hh : 𝓢'(ℝ, ℂ))

lemma S_apply (ψ : 𝓢(E2, ℂ)) : S ψ = ∫ s : ℝ, ψ (gl s) • hh s := by
  show (toTemperedDistributionCLM ℝ ℂ volume hh) (compCLM ℂ gl_temp gl_upper ψ) = _
  exact (toTemperedDistributionCLM_apply_apply volume hh _).trans rfl

lemma inner_gl (x : E2) (s : ℝ) : inner ℝ x (gl s) = s * x 0 + -(x 1) := by
  simp [gl, lin, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]

noncomputable def ff (x : E2) : ℂ := ((Real.fourierChar (-(x 1)) : Circle) : ℂ) * W0 (x 0)

lemma ff_cont : Continuous ff := by
  unfold ff
  refine Continuous.mul ?_ (W0.continuous.comp (PiLp.continuous_apply 2 _ 0))
  exact continuous_subtype_val.comp (Real.continuous_fourierChar.comp
    (PiLp.continuous_apply 2 _ 1).neg)

lemma inner_int (x : E2) :
    ∫ s : ℝ, ((Real.fourierChar (inner ℝ x (gl s)) : Circle) : ℂ) * hh s = ff x := by
  have h1 : 𝓕⁻ (⇑hh) (x 0) = W0 (x 0) := by
    rw [← fourierInv_coe, hh, FourierPair.fourierInv_fourier_eq]
  rw [Real.fourierInv_eq] at h1
  simp_rw [inner_gl, AddChar.map_add_eq_mul, Circle.coe_mul, ff, ← h1, ← integral_const_mul]
  congr 1
  ext s
  simp only [Circle.smul_def, smul_eq_mul, RCLike.inner_apply, conj_trivial]
  ring_nf

theorem T_apply (φ : 𝓢(E2, ℂ)) : (𝓕⁻ S : 𝓢'(E2, ℂ)) φ = ∫ x, φ x * ff x := by
  rw [TemperedDistribution.fourierInv_apply, S_apply]
  simp_rw [fourierInv_coe, Real.fourierInv_eq, ← integral_smul_const]
  rw [integral_integral_swap]
  · congr 1
    ext x
    rw [← inner_int x, ← integral_const_mul]
    congr 1
    ext s
    simp only [Circle.smul_def, smul_eq_mul]
    ring
  · have hint : Integrable (fun z : ℝ × E2 => hh z.1 * φ z.2) (volume.prod volume) :=
      hh.integrable.mul_prod φ.integrable
    refine hint.mono ?_ (Filter.Eventually.of_forall fun z => ?_)
    · apply Continuous.aestronglyMeasurable
      refine Continuous.mul ?_ (hh.continuous.comp continuous_fst)
      refine Continuous.smul ?_ (φ.continuous.comp continuous_snd)
      refine continuous_subtype_val.comp (Real.continuous_fourierChar.comp ?_)
      exact continuous_inner.comp (continuous_snd.prodMk
        ((gl_temp.1.continuous).comp continuous_fst))
    · simp [Function.uncurry, Circle.smul_def, mul_comm, Circle.norm_coe]

def Cq : ConvexCone ℝ E2 where
  carrier := {x | 0 < x 0 ∧ 0 < x 1}
  smul_mem' := by
    intro c hc x hx
    exact ⟨by simpa using mul_pos hc hx.1, by simpa using mul_pos hc hx.2⟩
  add_mem' := by
    intro x hx y hy
    exact ⟨by simpa using add_pos hx.1 hy.1, by simpa using add_pos hx.2 hy.2⟩

lemma Cq_open : IsOpen (Cq : Set E2) :=
  (isOpen_lt continuous_const (PiLp.continuous_apply 2 _ 0)).inter
    (isOpen_lt continuous_const (PiLp.continuous_apply 2 _ 1))

end OMA.W238

open OMA.W238 MeasureTheory SchwartzMap FourierTransform in
theorem OMA.solution : type_of% @OMA.S_mo_482613.main := by
  refine ⟨2, ff, 𝓕⁻ S, Cq, ff_cont.locallyIntegrable, fun φ _ => T_apply φ, ?_, ?_, ?_, ?_⟩
  · intro hae
    have h0 : ff = 0 := (ff_cont.ae_eq_iff_eq volume continuous_const).1 hae
    have := congrFun h0 (EuclideanSpace.single 0 (-2))
    simp only [ff, Pi.zero_apply, mul_eq_zero, Circle.coe_ne_zero, false_or] at this
    simp at this
    exact W0_ne this
  · rw [Cq_open.interior_eq]
    refine ⟨EuclideanSpace.single 0 1 + EuclideanSpace.single 1 1, ?_⟩
    show 0 < _ ∧ 0 < _
    simp
  · intro x hx
    simp only [ff, W0_pos _ hx.1, mul_zero]
  · intro φ hφ
    rw [FourierInvPair.fourier_fourierInv_eq, S_apply]
    refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun s => ?_)
    have : φ (gl s) = 0 := by
      apply image_eq_zero_of_notMem_tsupport
      intro hs
      have := (Cq_open.interior_eq ▸ hφ hs : gl s ∈ (Cq : Set E2))
      have h2 : (0:ℝ) < gl s 1 := this.2
      rw [gl_apply1] at h2
      norm_num at h2
    simp [this]
