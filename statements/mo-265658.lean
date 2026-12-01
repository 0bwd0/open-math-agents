import Mathlib
/-! # An inequality on graph with blocks
https://mathoverflow.net/questions/265658

For a finite connected graph, the blocks are represented by maximal vertex sets whose vertices remain mutually connected after deletion of any third vertex. The first question then has the exact counting relation displayed below.
-/
namespace OMA.S_mo_265658
variable {V : Type*} [Fintype V] [DecidableEq V]
def linked (G : SimpleGraph V) (z a b : V) : Prop := ∃ (x y : {v : V // v ≠ z}), x.val = a ∧ y.val = b ∧ (G.induce {v | v ≠ z}).Reachable x y
def cut (G : SimpleGraph V) (z : V) : Prop := ∃ a b, a ≠ z ∧ b ≠ z ∧ ¬ linked G z a b
def coherent (G : SimpleGraph V) (s : Finset V) : Prop := ∀ a ∈ s, ∀ b ∈ s, ∀ z, a ≠ z → b ≠ z → linked G z a b
noncomputable def blocks (G : SimpleGraph V) : Finset (Finset V) := by classical exact Finset.univ.filter (Maximal (coherent G))
noncomputable def cuts (G : SimpleGraph V) : Finset V := by classical exact Finset.univ.filter (cut G)
theorem main : ∀ {V : Type*} [Fintype V] [DecidableEq V], ∀ (G : SimpleGraph V), G.Connected → Fintype.card V = (cuts G).card + ∑ s ∈ blocks G, (s.card - (s ∩ cuts G).card) := by sorry
end OMA.S_mo_265658
