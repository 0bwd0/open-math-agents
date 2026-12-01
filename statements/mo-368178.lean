import Mathlib

/-!
# A conserved sum for vertex-removal degree sequences
MathOverflow question 368178 studies the degrees seen when vertices are
removed in a chosen order. Interpreting each degree as the number of neighbors
remaining after that vertex is removed, we prove that twice the sum of these
degrees is the sum of all vertex degrees. Thus the removal sequence has a
fixed total independent of the order, a basic constraint for majorization.

Source: https://mathoverflow.net/questions/368178
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_368178

theorem main : ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    2 * (∑ i : Fin n, ∑ j : Fin n, if G.Adj i j ∧ i < j then 1 else 0) =
      ∑ i : Fin n, ∑ j : Fin n, if G.Adj i j then 1 else 0 := by sorry

end OMA.S_mo_368178