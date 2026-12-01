import Mathlib
/-! # Noisy bases for linear functions
https://mathoverflow.net/questions/42806

For any prescribed sample budget and positive noise levels, characterize the admissible collections by containment in a dilated symmetric polytope.
-/
namespace OMA.S_mo_42806
abbrev V (n : ℕ) := EuclideanSpace ℝ (Fin n)
def vertices {n : ℕ} (I : Finset (V n)) (r : ℝ) : Set (V n) :=
  insert 0 (((fun z => r • z) '' (I : Set (V n))) ∪ ((fun z => (-r) • z) '' (I : Set (V n))))
theorem main : ∀ (n k : ℕ) (C : Set (V n)) (α β : ℝ), 0 < α → α < β →
  ((∀ x : V n, ∃ I : Finset (V n), ↑I ⊆ C ∧ I.card ≤ k ∧ ∀ x' : V n,
    (∀ y ∈ I, abs (inner ℝ y x - inner ℝ y x') ≤ α) → ∀ y ∈ C, abs (inner ℝ y x - inner ℝ y x') ≤ β) ↔
  ∃ I : Finset (V n), ↑I ⊆ C ∧ I.card ≤ k ∧ C ⊆ convexHull ℝ (vertices I (β / α))) := by sorry
end OMA.S_mo_42806
