import Mathlib

/-! # Two disjoint trees
https://mathoverflow.net/questions/308423

Part I: obstructions of arbitrarily large terminal size on one side, invisible to all equal-size subpairs.
-/
namespace OMA.S_mo_308423

def Independent {V : Type*} (G : SimpleGraph V) (A B : Finset V) : Prop :=
  ∃ X Y : Set V, (A : Set V) ⊆ X ∧ (B : Set V) ⊆ Y ∧ Disjoint X Y ∧
    (∃ T ≤ G.induce X, T.IsTree) ∧ (∃ T ≤ G.induce Y, T.IsTree)

theorem main : ∀ n : ℕ, 3 ≤ n → ∃ (G : SimpleGraph (Fin n ⊕ Bool)) (A B : Finset (Fin n ⊕ Bool)),
    G.Connected ∧ A.card = n ∧ B.card = 2 ∧ Disjoint A B ∧ ¬ Independent G A B ∧
    ∀ C ⊆ A, ∀ D ⊆ B, C.card = D.card → Independent G C D := by sorry

end OMA.S_mo_308423
