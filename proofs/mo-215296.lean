import OMAStatements.S_mo_215296

open OMA.S_mo_215296 in
theorem OMA.solution : type_of% @OMA.S_mo_215296.main := by
  intro r hr hr'
  have pos (x y : ℝ) (hne : x ≠ 0 ∨ y ≠ 0) : 0 < (1-r)*(x^2+y^2) := by
    apply mul_pos (by linarith)
    rcases hne with h|h <;> positivity
  refine ⟨fun x y h => ?_, fun x y h => ?_, ?_, ?_⟩
  · nlinarith [pos x y h, mul_nonneg hr.le (sq_nonneg (x+y))]
  · nlinarith [pos x y h, mul_nonneg hr.le (sq_nonneg (x-y))]
  · intro he
    have h := congrFun (congrFun he 0) 1
    change r = -r at h
    linarith
  · simp only [D, sub_neg_eq_add, ← sub_eq_add_neg]
    rw [add_comm (Real.log (1+r)^2)]
