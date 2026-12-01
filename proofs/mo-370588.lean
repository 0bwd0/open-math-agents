import OMAStatements.S_mo_370588
import Mathlib

open OMA.S_mo_370588 OMA.S_mo_370588.Root

theorem OMA.solution : type_of% @OMA.S_mo_370588.main := by
  refine ⟨(a,c,b), ⟨?_, ?_⟩, ?_⟩
  · decide
  · rintro ⟨u,v,w⟩
    cases u <;> cases v <;> cases w <;> decide
  · intro h
    exact h.2.1 rfl
