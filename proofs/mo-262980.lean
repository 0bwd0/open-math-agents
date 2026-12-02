import OMAStatements.S_mo_262980
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_262980.main := by
  intro a b
  refine ⟨((if 0 ≤ a*1+b then (1:ℝ) else 0) - (if 0 ≤ a*(-1)+b then (1:ℝ) else 0))/2,
    ((if 0 ≤ a*1+b then (1:ℝ) else 0) + (if 0 ≤ a*(-1)+b then (1:ℝ) else 0))/2, ?_⟩
  rintro x (rfl | rfl) <;> ring
