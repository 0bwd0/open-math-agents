import OMAStatements.S_mo_405202
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_405202.main := by
  intro F G hF hG x hx
  obtain ⟨hf1, hf2⟩ := hF x hx
  obtain ⟨hg1, hg2⟩ := hG x hx
  have hsq : ‖-(‖x‖ ^ 2) • F x + (2 * inner ℝ (F x) (G x)) • G x‖ ^ 2 = 1 := by
    rw [norm_add_sq_real, norm_smul, norm_smul, hx]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      hf1, hg1, real_inner_self_eq_norm_sq, Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  refine ⟨?_, ?_⟩
  · have h0 := norm_nonneg (-(‖x‖ ^ 2) • F x + (2 * inner ℝ (F x) (G x)) • G x)
    nlinarith
  · simp only [inner_add_left, real_inner_smul_left, hf2, hg2]
    ring

