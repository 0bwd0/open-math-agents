import OMAStatements.S_mo_424934
import Mathlib
open MeasureTheory ContinuousLinearMap
private lemma anti {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] (A : E →L[ℝ] F) (C : NNReal) (h : ∀ x, ‖x‖ ≤ (C : ℝ) * ‖A x‖) : AntilipschitzWith C A := by
  apply AntilipschitzWith.of_le_mul_dist
  intro x y
  simpa [dist_eq_norm] using h (x-y)

theorem OMA.solution : type_of% @OMA.S_mo_424934.main := by
  intro X H m P hp n i h k hk J hJ hc
  constructor
  · rintro ⟨C, hC, h⟩
    refine ⟨(anti J ⟨C,hC.le⟩ h).injective, ?_⟩
    let A := (adjoint J).comp J
    have hA : IsCompactOperator A := hc.comp_clm J
    have lower (x : H) : ‖x‖ ≤ C^2 * ‖A x‖ := by
      by_cases hx : x = 0
      · simp [hx]
      have hp := norm_pos_iff.mpr hx
      have h1 := real_inner_le_norm (A x) x
      change inner ℝ ((adjoint J) (J x)) x ≤ _ at h1
      rw [adjoint_inner_left, real_inner_self_eq_norm_sq] at h1
      have h2 := mul_self_le_mul_self (norm_nonneg x) (h x)
      have h3 := mul_le_mul_of_nonneg_left h1 (sq_nonneg C)
      apply le_of_mul_le_mul_right (b := ‖x‖) _ hp
      nlinarith only [h2,h3]
    have ha := anti A ⟨C^2,sq_nonneg C⟩ lower
    obtain ⟨s, hs, hsub⟩ := hA.image_closedBall_subset_compact 1
    apply FiniteDimensional.of_isCompact_closedBall₀ ℝ (zero_lt_one : (0:ℝ)<1)
    apply ((ha.isClosedEmbedding A.uniformContinuous).isCompact_preimage hs).of_isClosed_subset Metric.isClosed_closedBall
    exact fun x hx => hsub ⟨x,hx,rfl⟩
  · rintro ⟨hi, hfin⟩
    have hr : IsClosed (Set.range J) := J.toLinearMap.range.closed_of_finiteDimensional
    obtain ⟨c, hc'⟩ := J.antilipschitz_of_injective_of_isClosed_range hi hr
    refine ⟨(c : ℝ) + 1, by positivity, fun f => ?_⟩
    have h := hc'.le_mul_dist f 0
    simp only [map_zero, dist_zero_right] at h
    nlinarith [norm_nonneg (J f)]
