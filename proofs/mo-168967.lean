import OMAStatements.S_mo_168967
import Mathlib

private def proj : Fin 3 →* Fin 2 where
  toFun x := if x = 0 then 0 else 1
  map_one' := by decide
  map_mul' := by decide

private def sec : Fin 2 →* Fin 3 where
  toFun x := if x = 0 then 0 else 1
  map_one' := by decide
  map_mul' := by decide

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_168967.main) := by
  intro h
  have hs : proj.comp sec = MonoidHom.id (Fin 2) := by ext x; fin_cases x <;> rfl
  obtain ⟨k, _, hu⟩ := h (Fin 3) (Fin 2) proj sec hs 0
  have hab : (1 : Fin 3) = 2 := (hu 1 (by decide)).trans (hu 2 (by decide)).symm
  exact (by decide : (1 : Fin 3) ≠ 2) hab
