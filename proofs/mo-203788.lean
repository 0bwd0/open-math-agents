import OMAStatements.S_mo_203788
import Mathlib

open Set Metric in
theorem OMA.solution : type_of% @OMA.S_mo_203788.main := by
  intro n hn Ω U φ d h
  refine ⟨1, one_pos, ?_⟩
  rcases Ω.eq_empty_or_nonempty with hΩ | hΩ
  · refine ⟨1, one_pos, 1, one_pos, ?_⟩
    intro x hx
    simp [hΩ] at hx
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) := by
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    infer_instance
  have hne : Ω ≠ univ := by
    intro hu
    have hb := h.domain_bounded
    rw [hu] at hb
    exact NormedSpace.unbounded_univ ℝ (EuclideanSpace ℝ (Fin n)) hb
  have hF : (frontier Ω).Nonempty := nonempty_frontier_iff.mpr ⟨hΩ, hne⟩
  have hFc : IsCompact (frontier Ω) := by
    apply Metric.isCompact_of_isClosed_isBounded isClosed_frontier
    exact h.domain_bounded.closure.subset frontier_subset_closure
  obtain ⟨δ, hδ, hδU⟩ := hFc.exists_cthickening_subset_open h.collar_open h.collar_contains
  have hKc : IsCompact (cthickening δ (frontier Ω)) := hFc.cthickening
  have hres := h.smooth_residual
  have hcont : ContinuousOn (fderiv ℝ (OMA.S_mo_203788.residual φ d)) U :=
    hres.continuousOn_fderiv_of_isOpen h.collar_open (by norm_num)
  obtain ⟨M, hM⟩ := hKc.exists_bound_of_continuousOn (hcont.mono hδU)
  refine ⟨max M 0 + 1, by positivity, δ, hδ, ?_⟩
  intro x _ hxd
  obtain ⟨y, hyF, hyd⟩ := hFc.exists_infDist_eq_dist hF x
  have hball : ball y δ ⊆ cthickening δ (frontier Ω) := by
    intro z hz
    exact mem_cthickening_of_dist_le z y δ _ hyF (le_of_lt (mem_ball.mp hz))
  have hxb : x ∈ ball y δ := by
    rw [mem_ball, ← hyd]; exact hxd
  have hdiff : ∀ z ∈ ball y δ,
      DifferentiableAt ℝ (OMA.S_mo_203788.residual φ d) z := by
    intro z hz
    exact (hres.contDiffAt (h.collar_open.mem_nhds (hδU (hball hz)))).differentiableAt
      (by norm_num)
  have hbd : ∀ z ∈ ball y δ, ‖fderiv ℝ (OMA.S_mo_203788.residual φ d) z‖ ≤ M :=
    fun z hz => hM z (hball hz)
  have key := (convex_ball y δ).norm_image_sub_le_of_norm_fderiv_le hdiff hbd
    (mem_ball_self hδ) hxb
  have hy0 : OMA.S_mo_203788.residual φ d y = 0 := (h.boundary_values y hyF).2
  rw [hy0, sub_zero, ← dist_eq_norm, ← hyd] at key
  have hxU : x ∈ U := hδU (hball hxb)
  have hunit := h.unit_normal x hxU
  have hin := abs_real_inner_le_norm (OMA.S_mo_203788.residual φ d x)
    (gradient d x)
  rw [hunit, mul_one] at hin
  have h0 : 0 ≤ infDist x (frontier Ω) := infDist_nonneg
  rw [pow_one]
  calc _ ≤ _ := hin
    _ ≤ M * infDist x (frontier Ω) := key
    _ ≤ max M 0 * infDist x (frontier Ω) := mul_le_mul_of_nonneg_right (le_max_left _ _) h0
    _ ≤ _ := by nlinarith
