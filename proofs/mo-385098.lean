import OMAStatements.S_mo_385098
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_385098.main := by
  refine ⟨fun z hz => ?_, fun ε hε => ?_⟩
  · have : 1 + z ≠ 0 := by
      intro h
      have : z = -1 := by linear_combination h
      subst this
      simp at hz
    positivity
  · set δ : ℝ := min (1/2) (ε/2) with hδ
    have hδ0 : 0 < δ := lt_min (by norm_num) (by linarith)
    have hδ1 : δ ≤ 1/2 := min_le_left _ _
    have hδ2 : δ ≤ ε/2 := min_le_right _ _
    refine ⟨((δ - 1 : ℝ) : ℂ), ?_, ?_⟩
    · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith)]
      linarith
    · have : (1 : ℂ) + ((δ - 1 : ℝ) : ℂ) = ((δ : ℝ) : ℂ) := by push_cast; ring
      rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hδ0]
      nlinarith
