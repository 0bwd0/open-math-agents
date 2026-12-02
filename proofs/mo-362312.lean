import OMAStatements.S_mo_362312
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_362312.main) := by
  intro h
  have hmono : MonotoneOn (fun a : ℝ => 1 + a) (Set.Ici 0) := fun a _ b _ hab => by
    simp only; linarith
  have key := h ℝ (fun x => 1 + |x|) (fun a => 1 + a) (fun a => 1 + a) 1 2 2 0 id
    (by fun_prop) (by fun_prop) (by fun_prop) hmono hmono
    (fun a ha => ⟨by linarith [show (0:ℝ) ≤ a from ha], by linarith [show (0:ℝ) ≤ a from ha]⟩)
    (fun x => ⟨by simp [Real.norm_eq_abs], by simp [Real.norm_eq_abs]⟩)
    (Filter.tendsto_atTop_add_const_left _ _ Filter.tendsto_id)
    zero_le_one (by norm_num)
    (fun a ha => by norm_num; nlinarith)
    (by norm_num) le_rfl differentiable_id rfl ?_ 0
  · rw [fderiv_id, ContinuousLinearMap.norm_id] at key
    norm_num at key
  · intro c c' hc hc' hd
    have hi : IntervalIntegrable c' MeasureTheory.volume 0 1 :=
      (hc'.mono (by rw [Set.uIcc_of_le zero_le_one])).intervalIntegrable
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hc hd hi
    simp only [id]
    rw [← hftc]
    refine (intervalIntegral.abs_integral_le_integral_abs zero_le_one).trans ?_
    apply intervalIntegral.integral_mono_on zero_le_one
    · exact hi.abs
    · apply ContinuousOn.intervalIntegrable
      rw [Set.uIcc_of_le zero_le_one]
      exact (continuous_const.add continuous_abs).comp_continuousOn hc |>.mul
        (continuous_norm.comp_continuousOn hc')
    · intro t _
      rw [Real.norm_eq_abs]
      nlinarith [abs_nonneg (c t), abs_nonneg (c' t)]
