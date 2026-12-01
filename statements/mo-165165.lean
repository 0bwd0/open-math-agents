import Mathlib

/-!
# Sum of Squares and Harmonic Functions
Source: https://mathoverflow.net/questions/165165

We test the universal existence claim at d = 2, k = 1. The constant
harmonic is b, and every homogeneous harmonic quadratic in two variables
has the form h*x² + j*x*y - h*y² (its Laplacian is twice the sum
of its diagonal coefficients). The values prescribed are b and h,
not their multiples by the decomposition coefficients. The nonzero
condition requires the resulting polynomial to be of degree two.
-/
namespace OMA.S_mo_165165

open MvPolynomial

def Realizable (a₀ a₁ : ℝ) : Prop :=
  ∃ (p : ℝ → ℝ → ℝ) (b h j c₀ c₁ : ℝ) (n : ℕ)
    (q : Fin n → MvPolynomial (Fin 2) ℝ),
    (∃ x y, p x y ≠ 0) ∧
    (∀ x y : ℝ, p x y = ∑ r : Fin n, (eval ![x,y] (q r)) ^ 2) ∧
    (∀ x y : ℝ, p x y = c₀ * (x ^ 2 + y ^ 2) * b +
      c₁ * (h * x ^ 2 + j * x * y - h * y ^ 2)) ∧
    b = a₀ ∧ h = a₁

theorem main : ∀ a₀ a₁ : ℝ, 0 ≤ a₀ → 0 ≤ a₁ → Realizable a₀ a₁ := by
  sorry
end OMA.S_mo_165165
