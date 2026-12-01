import OMAStatements.S_mo_192108
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_192108.main := by
  intro A _ _ h
  letI := h.toField
  exact Module.Projective.of_basis (Module.Free.chooseBasis (Subring.center A) A)
