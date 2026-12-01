import OMAStatements.S_mo_252787
import Mathlib

open CategoryTheory MonoidalCategory

theorem OMA.solution : type_of% @OMA.S_mo_252787.main := by
  intro X Y _ _ _ _ _ _ pull push lower upper a b F
  have c : (pull ⋙ tensorLeft F ⋙ lower) ⊣ (upper ⋙ ihom F ⋙ push) :=
    a.comp ((Closed.adj (X := F)).comp b)
  have d : tensorLeft (lower.obj F) ⊣ ihom (lower.obj F) := Closed.adj
  let e := conjugateIsoEquiv c d
  constructor
  · rintro ⟨p⟩
    exact ⟨e p.symm⟩
  · rintro ⟨v⟩
    exact ⟨(e.symm v).symm⟩
