import OMAStatements.S_mo_163354
import Mathlib
open OMA.S_mo_163354
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_163354.main) := by
  intro h
  obtain ⟨f, ⟨hf, hs⟩, _⟩ := h 2
  have e := hs 1 1 (0 : Fin 2)
  rw [one_mul, hf] at e
  have bad := congrArg (Polynomial.eval (0 : ℝ)) e
  simpa using bad
