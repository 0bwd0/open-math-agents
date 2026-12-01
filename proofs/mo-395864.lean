import OMAStatements.S_mo_395864
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_395864.main := by
  intro E _ _ _ _ p
  rintro ⟨μ, _, hμ⟩
  obtain ⟨w, hw⟩ := exists_norm_eq (E := E) (show (0 : ℝ) ≤ 1 by norm_num)
  let v : Metric.sphere (0 : E) 1 := ⟨w, by simpa [Metric.mem_sphere, dist_zero_right] using hw⟩
  let s : ℝ := max (μ v + 1) 1
  have hs : 0 < s := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hsgt : μ v < s := lt_of_lt_of_le (lt_add_of_pos_right (μ v) zero_lt_one) (le_max_left _ _)
  have hmem : s ∈ {s : ℝ | 0 < s ∧ dist (p + s • (v : E)) p = s} := by
    refine ⟨hs, ?_⟩
    simp [dist_eq_norm, v, norm_smul, hw, Real.norm_eq_abs, abs_of_pos hs]
  exact (not_le_of_gt hsgt) ((hμ v).1 hmem)
