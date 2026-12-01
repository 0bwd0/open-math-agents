import Mathlib
/-! # Geometric interpretation of singular values
https://mathoverflow.net/questions/17384
-/
namespace OMA.S_mo_17384
abbrev M (n : ℕ) := Matrix (Fin n) (Fin n) ℝ
noncomputable def singular {n : ℕ} (A : M n) (i : Fin n) : ℝ :=
  Real.sqrt ((Matrix.isHermitian_mul_conjTranspose_self A).eigenvalues i)
def body {n : ℕ} (A : M n) : Set (Fin n → ℝ) :=
  A.mulVec '' {x | ∑ i, |x i| ≤ 1}
def sqDist {n : ℕ} (x y : Fin n → ℝ) := ∑ i, (x i - y i)^2
/-- Do singular values determine the image of the cross-polytope up to Euclidean congruence? -/
theorem main : ∀ n : ℕ, 0 < n → ∀ A B : M n, A.det ≠ 0 → B.det ≠ 0 →
  singular A = singular B → ∃ e : body A ≃ body B,
    ∀ x y : body A, sqDist (e x).val (e y).val = sqDist x.val y.val := by sorry
end OMA.S_mo_17384
