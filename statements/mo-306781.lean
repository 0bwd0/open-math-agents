import Mathlib

/-!
# A Gray ordering of the two-subsets of four elements

As a finite example of the fixed-size subset Gray codes asked about in the
question, we list every 2-subset of a 4-element set exactly once, with
successive subsets sharing one element. Thus each step exchanges one
vertex for another.

Source: https://mathoverflow.net/questions/306781
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_306781

def gray : List (Finset (Fin 4)) :=
  [{0,1}, {0,2}, {0,3}, {1,3}, {1,2}, {2,3}]

theorem main : gray.Nodup ∧
    (∀ s : Finset (Fin 4), s ∈ gray ↔ s.card = 2) ∧
    (∀ p ∈ gray.zip gray.tail, (p.1 ∩ p.2).card = 1) := by sorry

end OMA.S_mo_306781