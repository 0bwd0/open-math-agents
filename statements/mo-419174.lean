import Mathlib

/-!
# Gaussian integral with Vandermonde determinant
[Source](https://mathoverflow.net/questions/419174)
-/

namespace OMA.S_mo_419174

noncomputable def vandermondeProd {N : ℕ} (x : Fin N → ℝ) : ℝ :=
  ∏ i : Fin N, ∏ j ∈ Finset.Ioi i, (x i - x j)

noncomputable def gaussVandermondeMatrix {N : ℕ} (a b : Fin N → ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j =>
    ∑ r ∈ Finset.range (j.val / 2 + 1),
      ((Nat.choose j.val (2 * r) * Nat.doubleFactorial (2 * r - 1) : ℕ) : ℝ) *
        (a i)⁻¹ ^ r * (b i / a i) ^ (j.val - 2 * r)

theorem main :
    ∀ (N : ℕ) (a b : Fin N → ℝ), (∀ k, 0 < a k) →
      (∫ x : Fin N → ℝ,
        Real.exp (-(1 / 2 : ℝ) * (∑ k, a k * x k ^ 2) + ∑ k, b k * x k) *
          vandermondeProd x) =
      (-1 : ℝ) ^ (N * (N - 1) / 2) *
        (∏ k, Real.sqrt (2 * Real.pi / a k) * Real.exp (b k ^ 2 / (2 * a k))) *
        (gaussVandermondeMatrix a b).det := by
  sorry

end OMA.S_mo_419174
