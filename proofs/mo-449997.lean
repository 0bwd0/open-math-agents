import OMAStatements.S_mo_449997
import Mathlib
open OMA.S_mo_449997
namespace Hinge
abbrev edge (L : List (Fin 7 × Fin 7)) := SimpleGraph.fromRel (fun x y => (x,y) ∈ L)
abbrev A := edge [(0,1),(1,2),(2,3),(0,4),(4,5),(5,6)]
abbrev B := edge [(0,2),(0,3),(1,3),(0,5),(0,6),(4,6)]
abbrev G := A ⊔ B
private theorem treeA : A.IsTree := by
  apply SimpleGraph.isTree_iff_connected_and_card.mpr
  constructor
  · decide
  · rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    decide
private theorem treeB : B.IsTree := by
  apply SimpleGraph.isTree_iff_connected_and_card.mpr
  constructor
  · decide
  · rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    decide
abbrev parts (i : Fin 2) : Finset (Fin 7) := if i = 0 then {0,1,2,3} else {0,4,5,6}
end Hinge
open Hinge
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_449997.main) := by
  intro h
  have d : DoubleTrees G := by
    intro u v _
    refine ⟨A,B,le_sup_left,le_sup_right,treeA,treeB,?_⟩
    have no : ∀ x y, ¬ (A.Adj x y ∧ B.Adj x y) := by decide
    intro x y ha hb
    exact (no x y ⟨ha,hb⟩).elim
  have r := (h 7 G (by decide) (treeA.connected.mono le_sup_left)).mpr d
  have bad := r 2 parts (by decide) (by decide) (by decide)
  exact (by decide : ¬ ((2 * (7 : ℤ) - 3) ≤ ∑ i, (2 * ((parts i).card : ℤ) - 3))) bad
