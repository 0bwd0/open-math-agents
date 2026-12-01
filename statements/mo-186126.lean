import Mathlib

namespace OMA.S_mo_186126

/-- For the 2×2 grid, whose four edges form a 4-cycle, there are exactly
four connected 3-edge subgraphs: omit any one edge. Each is a spanning
tree and no vertex of the 2×2 grid can have opposite grid neighbors.
This is the smallest nontrivial grid case, not a general counting formula.

Source: https://mathoverflow.net/questions/186126
Formalization: Cycle edges are indexed modulo 4; connectivity is expressed
by walks of length at most three, and the four edge sets are counted. -/
def Adj (S : Finset (Fin 4)) (a b : Fin 4) : Prop :=
  ∃ e ∈ S, (a=e ∧ b=e+1) ∨ (b=e ∧ a=e+1)

instance (S : Finset (Fin 4)) (a b : Fin 4) : Decidable (Adj S a b) := by
  unfold Adj
  infer_instance

def ShortConnected (S : Finset (Fin 4)) : Prop :=
  ∀ a b : Fin 4, a=b ∨ Adj S a b ∨
    (∃ u, Adj S a u ∧ Adj S u b) ∨
    (∃ u v, Adj S a u ∧ Adj S u v ∧ Adj S v b)

instance (S : Finset (Fin 4)) : Decidable (ShortConnected S) := by
  unfold ShortConnected
  infer_instance

theorem main :
    ((Finset.univ : Finset (Fin 4)).powerset.filter
      (fun S => S.card=3 ∧ ShortConnected S)).card = 4 := by
  sorry

end OMA.S_mo_186126