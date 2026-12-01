import Mathlib

/-! # Number of points in a lattice and an oblong box
https://mathoverflow.net/questions/361379

The proposed product-of-individual-moduli bound, allowing even an arbitrary
positive dimension-dependent factor in place of the numerical factor. A
cardinality upper bound is expressed by bounding every finite subset.
-/
namespace OMA.S_mo_361379

def points {n : ℕ} (N : Fin n → ℝ) (r : Fin n → ℤ)
    (A : Matrix (Fin n) (Fin n) ℤ) (b : Fin n → ℝ) : Set (Fin n → ℝ) :=
  {v | (∀ i, N i < v i ∧ v i ≤ 2 * N i) ∧
    ∀ i, ∃ k : ℤ, (∑ j, (A i j : ℝ) * v j) + b i = (r i : ℝ) * k}

theorem main : ∀ n : ℕ, 1 ≤ n → ∃ K : ℝ, 0 < K ∧
    ∀ (M C : ℝ) (N : Fin n → ℝ) (r : Fin n → ℤ)
      (A : Matrix (Fin n) (Fin n) ℤ) (b : Fin n → ℝ),
      1 ≤ M → (∀ i, M ≤ N i) → (∀ i, M ≤ (r i : ℝ)) →
      A.det ≠ 0 → (∀ i j, |(A i j : ℝ)| ≤ C) →
      ∀ T : Finset (Fin n → ℝ), (↑T : Set _) ⊆ points N r A b →
        (T.card : ℝ) ≤ K * C ^ n * ∏ i, (N i / (r i : ℝ)) := by sorry
end OMA.S_mo_361379
