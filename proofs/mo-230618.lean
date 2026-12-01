import OMAStatements.S_mo_230618
import Mathlib

open OMA.S_mo_230618
open scoped RealInnerProductSpace

private lemma fderiv_conformalExtension {n : ℕ} (i : Fin (n + 1))
    (x u : EuclideanSpace ℝ (Fin (n + 1))) :
    fderiv ℝ (conformalExtension i) x u =
      ⟪x, u⟫ • EuclideanSpace.single i (1 : ℝ) - ((x i) • u + (u i) • x) := by
  let E := EuclideanSpace ℝ (Fin (n + 1))
  let e : E := EuclideanSpace.single i (1 : ℝ)
  have hnorm : HasFDerivAt (fun y : E => ‖y‖ ^ 2)
      (2 • (innerSL ℝ x).comp (ContinuousLinearMap.id ℝ E)) x :=
    (hasFDerivAt_id (𝕜 := ℝ) x).norm_sq
  have hscalar : HasFDerivAt (fun y : E => (1 + ‖y‖ ^ 2) / 2)
      ((2 : ℝ)⁻¹ • (2 • (innerSL ℝ x).comp (ContinuousLinearMap.id ℝ E))) x := by
    have hmul := (hnorm.const_add (1 : ℝ)).const_mul (2 : ℝ)⁻¹
    exact hmul.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => by ring)
  have h1 : HasFDerivAt (fun y : E => ((1 + ‖y‖ ^ 2) / 2) • e)
      (((2 : ℝ)⁻¹ • (2 • (innerSL ℝ x).comp (ContinuousLinearMap.id ℝ E))).smulRight e) x :=
    hscalar.smul_const e
  have hproj : HasFDerivAt (fun y : E => y i) (EuclideanSpace.proj i : E →L[ℝ] ℝ) x :=
    (EuclideanSpace.proj i : E →L[ℝ] ℝ).hasFDerivAt
  have h2 : HasFDerivAt (fun y : E => (y i) • y)
      ((x i) • ContinuousLinearMap.id ℝ E +
        (EuclideanSpace.proj i : E →L[ℝ] ℝ).smulRight x) x :=
    hproj.smul (hasFDerivAt_id (𝕜 := ℝ) x)
  have hfull : HasFDerivAt (conformalExtension i) _ x := h1.sub h2
  rw [hfull.fderiv]
  simp [e, smul_eq_mul]
  rfl

theorem OMA.solution : type_of% @OMA.S_mo_230618.main := by
  intro n i
  let E := EuclideanSpace ℝ (Fin (n + 1))
  let e : E := EuclideanSpace.single i (1 : ℝ)
  have hsmooth : ContDiff ℝ ⊤ (conformalExtension i) := by
    have h1 : ContDiff ℝ ⊤ (fun x : E => ((1 + ‖x‖ ^ 2) / 2) • e) :=
      ((contDiff_const.add (contDiff_norm_sq ℝ)).div_const 2).smul contDiff_const
    have h2 : ContDiff ℝ ⊤ (fun x : E => (x i) • x) :=
      (EuclideanSpace.proj i : E →L[ℝ] ℝ).contDiff.smul contDiff_id
    exact h1.sub h2
  refine ⟨?_, hsmooth, ⟨hsmooth.contDiffOn, ?_⟩, ?_⟩
  · intro x hx
    have hnorm : ‖x‖ = 1 := by
      simpa [Metric.mem_sphere, dist_zero_right] using hx
    constructor
    · simp [sphericalGradCoord, inner_sub_left, real_inner_smul_left,
        EuclideanSpace.inner_single_left, hnorm]
    · intro v hv
      have hxv : ⟪x, v⟫ = 0 := by rw [real_inner_comm, hv]
      simp [sphericalGradCoord, inner_sub_left, real_inner_smul_left,
        EuclideanSpace.inner_single_left, hxv]
  · refine ⟨fun x => -(x i), ?_⟩
    intro x _ u v
    rw [fderiv_conformalExtension, fderiv_conformalExtension]
    simp only [inner_sub_left, inner_sub_right, inner_add_left, inner_add_right,
      real_inner_smul_left, real_inner_smul_right,
      EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_right,
      one_mul, starRingEnd_apply, star_trivial]
    rw [real_inner_comm u x]
    ring
  · intro x hx
    have hnorm : ‖x‖ = 1 := by
      simpa [Metric.mem_sphere, dist_zero_right] using hx
    simp [conformalExtension, sphericalGradCoord, hnorm]
