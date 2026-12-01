import OMAStatements.S_mo_16979
import Mathlib

open OMA.S_mo_16979

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_16979.main) := by
  intro h
  let TX := (Finset.univ : Finset (Finset (Fin 2))).filter (fun s => s.card ≤ 1)
  let TY := (Finset.univ : Finset (Finset (Fin 3))).filter (fun s => s.card ≤ 1)
  have hx : Half TX := by unfold Half; decide
  have hn : ¬ Lax TX TY := by unfold Lax; decide
  exact hn (h (Fin 2) (Fin 3) TX TY (Or.inl hx))
