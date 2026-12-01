import Mathlib

/-! # What are the eigenvalues of a square matrix added to a diagonal matrix with different diagonal elements?
https://mathoverflow.net/questions/236606

A row-sum approximation with separated clusters. The row centers and their
error radii need only entries of A (hence can also be obtained from its
spectral decomposition). When the gap exceeds twice a common row bound, the
two clusters lie on opposite sides of the midpoint.
-/
namespace OMA.S_mo_236606
open Matrix
open scoped BigOperators

noncomputable def radius {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) : ℝ :=
  ∑ j ∈ Finset.univ.erase i, |A i j|

theorem main : ∀ {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ), A.PosDef →
    ∀ (d : Fin n → ℝ) (d₁ d₂ R : ℝ), d₁ ∈ Set.range d → d₂ ∈ Set.range d →
    (∀ i, d i = d₁ ∨ d i = d₂) → d₁ < d₂ →
    (∀ i, |A i i| + radius A i ≤ R) → 2 * R < d₂ - d₁ →
    ∀ μ ∈ spectrum ℝ (A + diagonal d), ∃ i,
      |μ - (A i i + d i)| ≤ radius A i ∧
      ((d i = d₁ ∧ μ < (d₁ + d₂) / 2) ∨ (d i = d₂ ∧ (d₁ + d₂) / 2 < μ)) := by
  sorry
end OMA.S_mo_236606
