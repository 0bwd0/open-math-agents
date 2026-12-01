import OMAStatements.S_mo_441340
import Mathlib
open OMA.S_mo_441340

private theorem fiber_not_field : ¬ IsField (Fiber (-1) 0 3 3) := by
  intro hf
  let x : Fiber (-1) 0 3 3 := ⟨0,1⟩
  have hn : x ≠ 0 := by intro e; exact (by decide : (1 : ZMod 3) ≠ 0) (congrArg QuadraticAlgebra.im e)
  have hz : x*x = 0 := by apply QuadraticAlgebra.ext <;> decide
  letI := hf.toField
  exact hn ((mul_eq_zero.mp hz).resolve_left hn)

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_441340.main) := by
  intro h
  haveI : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hs : legendreSym 3 (-1) = -1 := by rw [legendreSym.at_neg_one (by decide)]; decide
  exact fiber_not_field (((h (-1) 0 3 1 2 (by decide) (by decide) squarefree_one (by decide) (by decide) 3).2 (by decide)).2 hs)
