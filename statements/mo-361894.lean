import Mathlib

/-! # Discriminant of elliptic curve (Frey-Hellegouarch), j-invariant and positive definite kernels, similarities?
https://mathoverflow.net/questions/361894

The edited question about the reciprocal j-invariant on the positive integers.
-/
namespace OMA.S_mo_361894

noncomputable def invJ (a b : ℕ+) : ℝ :=
  let x : ℝ := (a : ℕ)
  let y : ℝ := (b : ℕ)
  x^2*y^2*(x+y)^2 / (256*(x^2+x*y+y^2)^3)

theorem main : ∀ (n : ℕ) (x : Fin n → ℕ+),
    (Matrix.of fun i j => invJ (x i) (x j)).PosSemidef := by sorry
end OMA.S_mo_361894
