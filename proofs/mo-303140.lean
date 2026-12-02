import OMAStatements.S_mo_303140
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_303140.main := by
  intro A _ _ _ _ h
  exact ⟨NormedRing.algEquivComplexOfComplete (fun {a} => ⟨fun hu => hu.ne_zero, h a⟩)⟩
