import OMAStatements.S_mo_299522
import Mathlib

namespace OMA.S_mo_299522

def mk3 (a c d : Bool) : Fin 3 → Fin 3 → Bool := fun i j =>
  if i = j then false
  else if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then a
  else if (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) then c
  else d

theorem eq_mk3 (E : Fin 3 → Fin 3 → Bool) (h1 : ∀ i, E i i = false)
    (h2 : ∀ i j, E i j = E j i) : E = mk3 (E 0 1) (E 0 2) (E 1 2) := by
  funext i j
  have e10 := h2 1 0
  have e20 := h2 2 0
  have e21 := h2 2 1
  fin_cases i <;> fin_cases j <;> simp [mk3, h1, e10, e20, e21]

end OMA.S_mo_299522

theorem OMA.solution : type_of% @OMA.S_mo_299522.main := by
  intro E h1 h2
  rw [OMA.S_mo_299522.eq_mk3 E h1 h2]
  generalize E 0 1 = a
  generalize E 0 2 = c
  generalize E 1 2 = d
  cases a <;> cases c <;> cases d <;> decide
