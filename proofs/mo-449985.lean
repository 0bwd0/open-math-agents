import OMAStatements.S_mo_449985
import Mathlib

open Set

theorem OMA.solution : type_of% @OMA.S_mo_449985.main := by
  refine ⟨fun x => x / (1-x), id, 1, ?_, ?_, contDiff_id.contDiffOn, ?_, ?_⟩
  · apply contDiffOn_id.div (contDiffOn_const.sub contDiffOn_id)
    intro x hx
    exact ne_of_gt (sub_pos.mpr hx.2)
  · intro x hx
    exact div_pos hx.1 (sub_pos.mpr hx.2)
  · refine ⟨1/4, ?_, 1/2, ?_, ?_⟩ <;> norm_num [Set.mem_Ioo]
  · intro x hx
    have h : deriv (id : ℝ → ℝ) x = 1 := (hasDerivAt_id x).deriv
    simp only [h, id_eq, one_pow]
    field_simp [ne_of_gt hx.1, ne_of_gt (sub_pos.mpr hx.2)] <;> ring
