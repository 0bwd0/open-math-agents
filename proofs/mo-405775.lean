import OMAStatements.S_mo_405775
import Mathlib

open OMA.S_mo_405775

namespace Counter405775
-- Objects: a lower cone, the terminal cone, the two diagram objects, and a probe.
def degree (x y : Fin 5) : V :=
  if x = y ∨ (x = 0 ∧ (y = 1 ∨ y = 2 ∨ y = 3)) ∨ (x = 1 ∧ (y = 2 ∨ y = 3)) then 2
  else if x = 4 ∧ (y = 2 ∨ y = 3) then 1 else 0

def C : VCat (Fin 5) where
  hom := degree
  ident := by decide
  comp := by decide

def W (i : Bool) : V := if i then 1 else 2
def D (i : Bool) : Fin 5 := if i then 3 else 2
end Counter405775

open Counter405775 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_405775.main) := by
  intro h
  have term : TerminalCone C W D 1 := by
    unfold TerminalCone ConeAt
    decide
  have hr := (h (Fin 5) Bool C W D 1).mp term
  have weak : ∀ i, min (1 : V) (W i) ≤ C.hom 4 (D i) := by decide
  have bad := (hr 4 1).mpr weak
  exact (by decide : ¬ ((1 : V) ≤ C.hom 4 1)) bad
