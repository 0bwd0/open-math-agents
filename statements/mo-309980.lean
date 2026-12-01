import Mathlib

/-! # Which zero-diagonal matrices contain the all-one vector in their columns' conic hull?
https://mathoverflow.net/questions/309980

The determinant test answers the title question without first computing an inverse.
The last two proposed equivalences need correction: strict componentwise positivity
is impossible, and affine avoidance tests the transpose instead. -/
namespace OMA.S_mo_309980

open Matrix

abbrev M (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

def conicColumns {n : ℕ} (A : M n) : Prop :=
  ∃ x : Fin n → ℝ, (∀ i, 0 ≤ x i) ∧ A.mulVec x = 1

def positiveDiagonalAction {n : ℕ} (A : M n) : Prop :=
  ∀ d : Fin n → ℝ, (Matrix.diagonal d).trace = 1 →
    ∀ i, 0 < (A * Matrix.diagonal d).mulVec 1 i

def affineColumnsAvoidOrthant {n : ℕ} (A : M n) : Prop :=
  ¬ ∃ x : Fin n → ℝ, (∑ i, x i) = 1 ∧ ∀ i, 0 ≤ (-A).mulVec x i

theorem main : ∀ (n : ℕ) (A : M n), 0 < n → (∀ i, A i i = 0) →
    (∀ i j, 0 ≤ A i j) → A.det ≠ 0 →
    (conicColumns A ↔ ∀ i, 0 ≤ ∑ j, A⁻¹ i j) ∧
    (conicColumns A ↔ ∀ i, 0 ≤ A.det * (A.updateCol i 1).det) ∧
    ¬ positiveDiagonalAction A ∧
    (affineColumnsAvoidOrthant A ↔ conicColumns A.transpose) := by sorry

end OMA.S_mo_309980
