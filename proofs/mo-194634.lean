import OMAStatements.S_mo_194634

theorem OMA.solution : type_of% @OMA.S_mo_194634.main := by
  intro φ d c x h
  refine ⟨?_,by ring⟩
  have H := h.neg.exp.const_mul c
  change HasDerivAt (fun y => c * Real.exp (-φ y)) (c * (Real.exp (-φ x) * -d)) x at H
  convert H using 1 <;> ring
