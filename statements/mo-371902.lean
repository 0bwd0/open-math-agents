import Mathlib

/-!
# block diagonal approximation of (SPD) matrix
[Source](https://mathoverflow.net/questions/371902)
-/

namespace OMA.S_mo_371902

/-- The block-diagonal approximation of a matrix `A` with respect to a partition
`b : Fin n → Fin k` of indices into `k` blocks. -/
def blockDiag {n k : ℕ} (b : Fin n → Fin k) (A : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => if b i = b j then A i j else 0

/-- Theoretical guarantees for the block-diagonal approximation `D = blockDiag b A` of a real
symmetric (or SPD) matrix `A` partitioned into `k ≥ 1` blocks with spectrum in `[m, M]`:
1. `D` is symmetric with all eigenvalues in `[m, M]`;
2. The `L₂` (operator) norm of the difference satisfies the sharp bound
   `‖A - D‖₂ ≤ ((k - 1) / k) * (M - m)`;
3. If `A` is positive semidefinite (`0 ≤ m`), then `A ⪯ k • D` in the Loewner order;
4. The constant `(k - 1) / k` is sharp for every `k ≥ 1` and `0 < m ≤ M`, attained by an SPD
   matrix `A`. -/
theorem main :
    (∀ (n k : ℕ), 1 ≤ k → ∀ (b : Fin n → Fin k) (A : Matrix (Fin n) (Fin n) ℝ)
      (hA : A.IsHermitian) (m M : ℝ),
      m ≤ M →
      (∀ i, m ≤ hA.eigenvalues i ∧ hA.eigenvalues i ≤ M) →
      ∃ hD : (blockDiag b A).IsHermitian,
        (∀ i, m ≤ hD.eigenvalues i ∧ hD.eigenvalues i ≤ M) ∧
        ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (A - blockDiag b A)‖ ≤
          ((k - 1 : ℝ) / k) * (M - m) ∧
        (0 ≤ m → ∀ x : Fin n → ℝ,
          dotProduct x (A.mulVec x) ≤ (k : ℝ) * dotProduct x ((blockDiag b A).mulVec x))) ∧
    (∀ (k : ℕ), 1 ≤ k → ∀ (m M : ℝ), 0 < m → m ≤ M →
      ∃ (A : Matrix (Fin k) (Fin k) ℝ) (hA : A.PosDef),
        (∀ i, m ≤ hA.isHermitian.eigenvalues i ∧ hA.isHermitian.eigenvalues i ≤ M) ∧
        ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (A - blockDiag id A)‖ =
          ((k - 1 : ℝ) / k) * (M - m)) := by
  sorry

end OMA.S_mo_371902
