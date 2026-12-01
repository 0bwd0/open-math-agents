import OMAStatements.S_mo_452588
import Mathlib
open OMA.S_mo_452588
private def edges : Finset (Vert 5) := {{0,2},{1,3},{1,4},{2,4},{3,4}}
private def sub : Vert 5 := {1,2,3,4}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem calcFull : pd edges Finset.univ = 2 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem calcSub : pd edges sub = 2 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_452588.main) := by
  intro h
  have hh := h 5 edges sub (by decide) (by decide) (by decide) (by rw [calcFull]; decide)
  rw [calcFull, calcSub] at hh
  omega
