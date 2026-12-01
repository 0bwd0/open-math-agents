import Mathlib

/-! # Confused about the proof of a lemma about deleted products
https://mathoverflow.net/questions/425679 -/
namespace OMA.S_mo_425679

abbrev V := Fin 3 → ℝ

def triangle : Set V := {x | (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1}

def deleted : Set (V × V) := {z | z.1 ∈ triangle ∧ z.2 ∈ triangle ∧ z.1 ≠ z.2}

noncomputable def kept (z : V × V) (i : Fin 3) : ℝ := if z.2 i < z.1 i then z.1 i else 0

noncomputable def beta (z : V × V) : V := fun i => kept z i / ∑ j, kept z j

noncomputable def p (t : ℝ) : V := ![5/12, 1/3 + t, 1/4 - t]

noncomputable def q : V := ![1/4, 1/3, 5/12]

theorem main : (p 0, q) ∈ deleted ∧ ¬ ContinuousWithinAt beta deleted (p 0, q) := by sorry
end OMA.S_mo_425679
