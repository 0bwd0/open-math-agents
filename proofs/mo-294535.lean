import OMAStatements.S_mo_294535
import Mathlib

open CategoryTheory Limits

theorem OMA.solution : type_of% @OMA.S_mo_294535.main := by
  intro C D _ _ J K F _ _ S _ _
  let X := Discrete.functor (fun _ : S => ⊤_ (Sheaf J (Type _)))
  let Y := Discrete.functor (fun _ : S => ⊤_ (Sheaf K (Type _)))
  have e : X ⋙ F ≅ Y := Discrete.natIso (fun _ => PreservesTerminal.iso F)
  exact ⟨preservesColimitIso F X ≪≫ HasColimit.isoOfNatIso e⟩
