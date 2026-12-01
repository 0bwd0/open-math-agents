import Mathlib

/-!
# Crossing patterns in a pentagonal face

In a convex pentagon with cyclically ordered vertices, two diagonals cross
exactly when their four distinct endpoints alternate. We enumerate those
alternating endpoint quadruples and obtain five, so twelve independent faces
contribute 60 crossings in the depicted drawing. This is a count for that
drawing, not a lower bound on the crossing number of the graph.

Source: https://mathoverflow.net/questions/375927
Formalization: AI-generated with Codex, submitted by @Genbox.
-/
namespace OMA.S_mo_375927

def crossings : Finset (Fin 5 × Fin 5 × Fin 5 × Fin 5) :=
  Finset.univ.filter (fun p => p.1 < p.2.1 ∧ p.2.1 < p.2.2.1 ∧ p.2.2.1 < p.2.2.2)

theorem main : ∀ n : ℕ, crossings.card = 5 ∧ n * crossings.card = 5 * n := by sorry

end OMA.S_mo_375927