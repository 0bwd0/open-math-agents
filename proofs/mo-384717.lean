import OMAStatements.S_mo_384717
import Mathlib
open OMA.S_mo_384717
theorem OMA.solution : type_of% @OMA.S_mo_384717.main := by
  intro n _ f p ha hs hq hn
  obtain ⟨c, hc, hq⟩ := hq
  have hf : Continuous f := continuousOn_univ.mp ha.continuousOn
  refine isProperMap_iff_isCompact_preimage.mpr ⟨hf, ?_⟩
  intro K hK
  obtain ⟨r, hr⟩ := hK.isBounded.subset_closedBall 0
  refine (isCompact_closedBall (0 : E n) (max 1 (r / c))).of_isClosed_subset (hK.isClosed.preimage hf) ?_
  intro x hx
  have h := hr hx
  change f x ∈ Metric.closedBall 0 r at h
  rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at h
  have hle : c * ‖x‖ ^ 2 ≤ r := (hq x).trans ((le_hasSum (hs x) 2 (fun j hj => hn j hj x)).trans ((le_abs_self _).trans h))
  rw [Metric.mem_closedBall, dist_zero_right]
  by_cases hx' : ‖x‖ ≤ 1
  · exact hx'.trans (le_max_left _ _)
  · apply le_trans _ (le_max_right _ _)
    apply (le_div_iff₀ hc).mpr
    have hpow : ‖x‖ ≤ ‖x‖ ^ 2 := by nlinarith [mul_nonneg (norm_nonneg x) (sub_nonneg.mpr (le_of_not_ge hx'))]
    nlinarith [mul_le_mul_of_nonneg_left hpow hc.le]
