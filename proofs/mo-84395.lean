import OMAStatements.S_mo_84395
import Mathlib
open OMA.S_mo_84395
namespace RPwitness
private def K1 : Faces := [[0]]
private def L1 : Faces := [[0]]
private def K2 := attach K1 L1 1
private def L2 : Faces := [[0],[1],[0,1]]
private def K3 := attach K2 L2 2
private def L3 : Faces := [[0],[1],[2],[0,2]]
private def K4 := attach K3 L3 3
private def L4 : Faces := [[0],[1],[2],[3],[0,3],[1,2],[1,3]]
private def K5 := attach K4 L4 4
private def L5 : Faces := [[0],[1],[2],[3],[4],[0,4],[0,1],[2,3],[2,4],[1,3]]
private def K := attach K5 L5 5
private def c : Coeff := fun s => if s = [0,1] ∨ s = [1,3] then 1 else if s = [0,3] then -1 else 0
private def b : Coeff := fun s => if s ∈ ([[0,3,4],[0,4,5],[1,2,4],[2,3,5]] : Faces) then -1 else 1
private theorem built : Built 6 K := by
  exact Built.step (S := L5) (Built.step (S := L4) (Built.step (S := L3) (Built.step (S := L2) (Built.step (S := L1) Built.start (by unfold Subcomplex; decide)) (by unfold Subcomplex; decide)) (by unfold Subcomplex; decide)) (by unfold Subcomplex; decide)) (by unfold Subcomplex; decide)
end RPwitness
open RPwitness
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_84395.main) := by
  intro h
  obtain ⟨a, ha⟩ := h 6 K built 1 c (Or.inr (by decide)) 2 (by decide) ⟨b, by decide⟩
  have e1 := ha [0,1] (by decide) rfl
  have e2 := ha [1,2] (by decide) rfl
  have e3 := ha [1,4] (by decide) rfl
  have e4 := ha [3,4] (by decide) rfl
  have e5 := ha [0,4] (by decide) rfl
  have e6 := ha [0,5] (by decide) rfl
  change (a [0,1,2] + (a [0,1,5] + 0)) - 0 = 1 at e1
  change (a [0,1,2] + (a [1,2,4] + 0)) - 0 = 0 at e2
  change 0 - (a [1,2,4] + (a [1,3,4] + 0)) = 0 at e3
  change (a [0,3,4] + (a [1,3,4] + 0)) - 0 = 0 at e4
  change (a [0,4,5] + 0) - (a [0,3,4] + 0) = 0 at e5
  change 0 - (a [0,4,5] + (a [0,1,5] + 0)) = 0 at e6
  omega
