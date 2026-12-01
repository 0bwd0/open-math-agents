import Mathlib
/-! # Vertex cover in bipartite graphs with bounds on cost and size
https://mathoverflow.net/questions/429002

Explicit polynomial reduction from CLIQUE. The input edge list consists of
2-subsets. The output graph has a private leaf at each vertex, and one
right vertex adjacent to the endpoints of each input edge.
-/
namespace OMA.S_mo_429002
open Finset

def Feasible {α β : Type*} (L : Finset α) (R : Finset β) (adj : α → β → Prop)
    (a : α → ℕ) (b : β → ℕ) (C S : ℕ) : Prop :=
  ∃ X ⊆ L, ∃ Y ⊆ R, (∀ x ∈ L, ∀ y ∈ R, adj x y → x ∈ X ∨ y ∈ Y) ∧
    (∑ x ∈ X, a x) + (∑ y ∈ Y, b y) ≤ C ∧ X.card + Y.card ≤ S

def incidence {n : ℕ} (i : Fin n) : Fin n ⊕ Finset (Fin n) → Prop
  | .inl j => i = j
  | .inr e => i ∈ e

theorem main : ∀ (n k : ℕ) (E : Finset (Finset (Fin n))),
    0 < n → k ≤ n → (∀ e ∈ E, e.card = 2) →
    ((∃ K : Finset (Fin n), K.card = k ∧ K.powersetCard 2 ⊆ E) ↔
    Feasible univ ((univ : Finset (Fin n)).disjSum E) incidence
      (fun _ => 1) (fun _ => 0) k (n + E.card - k.choose 2)) := by sorry
end OMA.S_mo_429002
