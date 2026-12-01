import Mathlib
/-! # Regarding rigid graphs in the plane
https://mathoverflow.net/questions/449997

Use Theorem 1 to express rigidity. A decomposition may be replaced by the induced subgraphs on its vertex sets without changing its cost. Two trees in the doubled graph project to simple spanning trees, whose only possible common edge is the doubled one (and conversely).
-/
namespace OMA.S_mo_449997
abbrev V (n : ℕ) := Fin n

def Rigid {n : ℕ} (G : SimpleGraph (V n)) : Prop :=
  ∀ (k : ℕ) (s : Fin k → Finset (V n)),
    (∀ i, ∃ a ∈ s i, ∃ b ∈ s i, G.Adj a b) →
    (∀ a, ∃ i, a ∈ s i) →
    (∀ a b, G.Adj a b → ∃ i, a ∈ s i ∧ b ∈ s i) →
    (2 * (n : ℤ) - 3 ≤ ∑ i, (2 * ((s i).card : ℤ) - 3))

def DoubleTrees {n : ℕ} (G : SimpleGraph (V n)) : Prop :=
  ∀ u v, G.Adj u v → ∃ A B : SimpleGraph (V n),
    A ≤ G ∧ B ≤ G ∧ A.IsTree ∧ B.IsTree ∧
    ∀ x y, A.Adj x y → B.Adj x y → s(x,y) = s(u,v)

theorem main : ∀ (n : ℕ) (G : SimpleGraph (V n)), 2 ≤ n → G.Connected →
  (Rigid G ↔ DoubleTrees G) := by sorry
end OMA.S_mo_449997
