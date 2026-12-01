import Mathlib

/-! # Upper bound on the number of induced subgraphs of the square lattice with all degrees even
Source: https://mathoverflow.net/questions/315477
-/
namespace OMA.S_mo_315477

abbrev Vertex (n m : ℕ) := Fin n × Fin m

def adjacent {n m : ℕ} (x y : Vertex n m) : Prop :=
  (x.1 = y.1 ∧ (x.2.val + 1 = y.2.val ∨ y.2.val + 1 = x.2.val)) ∨
  (x.2 = y.2 ∧ (x.1.val + 1 = y.1.val ∨ y.1.val + 1 = x.1.val))

instance {n m} (x y : Vertex n m) : Decidable (adjacent x y) := by
  unfold adjacent; infer_instance

def neighbors {n m} (x : Vertex n m) := Finset.univ.filter (adjacent x)

def admissible {n m} (s : Finset (Vertex n m)) := ∀ v ∈ s, Even ((neighbors v ∩ s).card)

open Classical in
noncomputable def count (n m k : ℕ) :=
  (((Finset.univ : Finset (Vertex n m)).powersetCard k).filter admissible).card

/-- For any choice of test vertex of lattice degree d, discount k-sets inducing degree one there. -/
theorem main : ∀ (n m k : ℕ), 0 < n → 0 < m → ∀ v : Vertex n m,
    let d := (neighbors v).card
    count n m k ≤ (n*m).choose k - (if 2 ≤ k then d * (n*m - (d+1)).choose (k-2) else 0) := by
  sorry

end OMA.S_mo_315477
