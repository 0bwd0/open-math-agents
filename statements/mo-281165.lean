import Mathlib
/-! # Sufficient conditions for positive semidefiniteness of block matrix
https://mathoverflow.net/questions/281165

A comparison-matrix test: use lower Rayleigh bounds on the diagonal blocks and
negative upper bounds for the bilinear norms of the off-diagonal blocks. -/
namespace OMA.S_mo_281165
open scoped BigOperators
noncomputable def length {d : ℕ} (u : Fin d → ℝ) : ℝ := Real.sqrt (∑ k, u k ^ 2)
noncomputable def form {d : ℕ} (B : Matrix (Fin d) (Fin d) ℝ) (u v : Fin d → ℝ) : ℝ :=
  ∑ k, ∑ l, u k * B k l * v l

theorem main : ∀ (n d : ℕ), 0 < n → 0 < d →
    ∀ (A : Matrix (Fin n × Fin d) (Fin n × Fin d) ℝ) (M : Matrix (Fin n) (Fin n) ℝ),
    A.IsHermitian →
    (∀ i (u : Fin d → ℝ), M i i * length u ^ 2 ≤ form (fun k l => A (i,k) (i,l)) u u) →
    (∀ i j, i ≠ j → ∀ u v, |form (fun k l => A (i,k) (j,l)) u v| ≤ M i j * length u * length v) →
    (Matrix.of (fun i j => if i = j then M i j else -M i j)).PosSemidef → A.PosSemidef := by sorry
end OMA.S_mo_281165
