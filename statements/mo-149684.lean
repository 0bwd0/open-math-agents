import Mathlib

/-!
# Hamiltonian Matroids
[Source](https://mathoverflow.net/questions/149684)
-/

namespace OMA.S_mo_149684

/-- A subset `C` is a Hamiltonian cycle of a matroid `M` if there exist a base `B` of `M`
and an element `e ∈ M.E \ B` such that `C = insert e B` is a circuit of `M`. -/
def IsHamiltonianCycle {α : Type*} (M : Matroid α) (C : Set α) : Prop :=
  ∃ B, M.IsBase B ∧ ∃ e ∈ M.E \ B, C = insert e B ∧ M.IsCircuit C

/-- A subset `H` is a hyperplane of a matroid `M` if it is a maximal non-spanning subset
of the ground set `M.E`. -/
def IsHyperplane {α : Type*} (M : Matroid α) (H : Set α) : Prop :=
  Maximal (fun X ↦ X ⊆ M.E ∧ ¬ M.Spanning X) H

theorem main : ∀ {α : Type*} (M : Matroid α) (C : Set α),
    ((IsHamiltonianCycle M C ∧ IsHamiltonianCycle M✶ C) ↔
      (M.IsCircuit C ∧ M.Spanning C ∧ M.Indep (M.E \ C) ∧ IsHyperplane M (M.E \ C))) ∧
    ((IsHamiltonianCycle M C ∧ IsHamiltonianCycle M✶ C) ↔
      (C ⊆ M.E ∧ C.Nonempty ∧ ∀ e ∈ C, M.IsBase (C \ {e}) ∧ M.IsBase (insert e (M.E \ C)))) := by
  sorry

end OMA.S_mo_149684
