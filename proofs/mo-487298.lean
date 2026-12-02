import OMAStatements.S_mo_487298
import Mathlib

open scoped ContDiff

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_487298.main) := by
  intro h
  have key := h ℝ ℝ (-1) 1 (fun t => max t 0) (by norm_num)
    ((continuous_id.max continuous_const).continuousOn)
  have hmono : MonotoneOn (fun t : ℝ => max t 0) (Set.Icc (-1) 1) :=
    fun x _ y _ hxy => max_le_max hxy le_rfl
  have hv := hmono.eVariationOn_eq (a := -1) (b := 1) (by norm_num) (by norm_num)
  rw [Set.inter_self] at hv
  have hs := key (by rw [BoundedVariationOn, hv]; exact ENNReal.ofReal_ne_top)
    (by rw [hv, edist_dist, Real.dist_eq]; norm_num)
  have hd : ContDiffOn ℝ ∞ (fun t : ℝ => max t 0) (Set.Icc (-1) 1) :=
    contMDiffOn_iff_contDiffOn.mp hs
  have hda : DifferentiableAt ℝ (fun t : ℝ => max t 0) 0 :=
    (hd.differentiableOn (by simp)).differentiableAt (Icc_mem_nhds (by norm_num) (by norm_num))
  apply not_differentiableAt_abs_zero
  have : (abs : ℝ → ℝ) = fun t => 2 * max t 0 - t := by
    funext t; rcases le_total t 0 with h | h
    · rw [abs_of_nonpos h, max_eq_right h]; ring
    · rw [abs_of_nonneg h, max_eq_left h]; ring
  rw [this]
  exact (hda.const_mul 2).sub differentiableAt_id
