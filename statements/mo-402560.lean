import Mathlib

/-!
# Function annihilated by ideal in universal envelope
https://mathoverflow.net/questions/402560

We test the assertion on the circle. Smooth functions on the circle are
represented by their smooth periodic lifts in the real angle coordinate.
The complex enveloping algebra is the polynomial algebra in the angular
derivative, since the Lie algebra has a single basis vector.
-/
namespace OMA.S_mo_402560

open scoped ContDiff

noncomputable def act (p : Polynomial ℂ) (f : ℝ → ℂ) (x : ℝ) : ℂ :=
  p.sum fun n c => c * iteratedDeriv n f x

theorem main : ∀ J : Ideal (Polynomial ℂ), J ≠ ⊤ →
    ∃ f : ℝ → ℂ, ContDiff ℝ ∞ f ∧ Function.Periodic f (2 * Real.pi) ∧ f ≠ 0 ∧
      ∀ p ∈ J, ∀ x, act p f x = 0 := by sorry

end OMA.S_mo_402560
