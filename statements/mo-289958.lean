import Mathlib

/-! # For what (other) families of graphs does the clique-coclique bound hold?
https://mathoverflow.net/questions/289958

Triangle-free graphs with a perfect matching, without a bipartiteness assumption.
The matching is represented by the involution sending each vertex to its partner.
-/
namespace OMA.S_mo_289958

theorem main : ∀ {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V),
    (∀ a b c : V, G.Adj a b → G.Adj a c → ¬ G.Adj b c) →
    (∃ m : V → V, Function.Involutive m ∧ ∀ v, G.Adj v (m v)) →
    ∀ C I : Finset V, G.IsClique (C : Set V) → G.IsIndepSet (I : Set V) →
      C.card * I.card ≤ Fintype.card V := by sorry

end OMA.S_mo_289958
