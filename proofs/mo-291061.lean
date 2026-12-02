import OMAStatements.S_mo_291061
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_291061.main) := by
  intro H
  let f : LatticeHom (Bool × Bool) Bool :=
    { toFun := Prod.fst, map_sup' := fun _ _ => rfl, map_inf' := fun _ _ => rfl }
  let g : LatticeHom (Bool × Bool) Bool :=
    { toFun := Prod.snd, map_sup' := fun _ _ => rfl, map_inf' := fun _ _ => rfl }
  obtain ⟨h, hh⟩ := H (Bool × Bool) Bool f g
  have e : h ((true, false) ⊓ (false, true)) = h (true, false) ⊓ h (false, true) := map_inf h _ _
  rw [hh, hh, hh] at e
  exact absurd e (by decide)

