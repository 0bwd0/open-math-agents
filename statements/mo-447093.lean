import Mathlib

/-! # Number of ways to decompose a full binary tree
https://mathoverflow.net/questions/447093

Number the vertices of the fixed rooted tree in parent-before-child order, with
root 0.  A partition into connected pieces is represented canonically by
labelling every vertex with the top vertex of its piece. A vertex is either
that top or inherits its parent's label. At a binary fork fullness of the
pieces means that the children either both start new pieces or neither does.
-/
namespace OMA.S_mo_447093

abbrev V (n : ℕ) := Fin (n+1)

def children {n : ℕ} (p : V n → V n) (u : V n) : Finset (V n) :=
  Finset.univ.filter fun v => v ≠ 0 ∧ p v = u

def forks {n : ℕ} (p : V n → V n) : Finset (V n) :=
  Finset.univ.filter fun u => (children p u).Nonempty

/-- The blocks of the partition are the nonempty fibers of `label`. -/
structure Partition {n : ℕ} (p : V n → V n) where
  label : V n → V n
  above : ∀ v, label v ≤ v
  connected : ∀ v, label v = v ∨ label v = label (p v)
  full : ∀ u, ∀ v ∈ children p u, ∀ w ∈ children p u,
    (label v = label u ↔ label w = label u)

theorem main : ∀ (n : ℕ) (p : V n → V n), p 0 = 0 →
    (∀ v, v ≠ 0 → p v < v) →
    (∀ u, (children p u).card = 0 ∨ (children p u).card = 2) →
    Nat.card (Partition p) = 2 ^ (forks p).card := by sorry

end OMA.S_mo_447093
