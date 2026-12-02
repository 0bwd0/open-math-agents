import OMAStatements.S_mo_290056
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_290056.main := by
  intro α _ f
  exact ⟨OrderHom.map_lfp f, fun a h => OrderHom.lfp_le_fixed f h⟩
