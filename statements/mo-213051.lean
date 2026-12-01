import Mathlib

/-! # Dense Hopf star-subalgebra of compact quantum groups and cancellation laws
https://mathoverflow.net/questions/213051

Work in the coefficient algebra `A₀` with the restricted algebraic coproduct.
-/
namespace OMA.S_mo_213051
open scoped TensorProduct

def coefficients {A : Type*} [Ring A] [Algebra ℂ A] [StarRing A]
    (Δ : A →ₗ[ℂ] A ⊗[ℂ] A) : Set A :=
  {x | ∃ (n : ℕ) (u : Matrix (Fin n) (Fin n) A),
    u * u.conjTranspose = 1 ∧ u.conjTranspose * u = 1 ∧
    (∀ i j, Δ (u i j) = ∑ k, (u i k) ⊗ₜ[ℂ] (u k j)) ∧
    ∃ i j, x = u i j}

theorem main : ∀ {A₀ : Type*} [Ring A₀] [Nontrivial A₀] [Algebra ℂ A₀] [StarRing A₀]
    (Δ : A₀ →ₗ[ℂ] A₀ ⊗[ℂ] A₀),
    Submodule.span ℂ (coefficients Δ) = ⊤ →
    Submodule.span ℂ {z | ∃ a b : A₀, z = Δ a * ((1 : A₀) ⊗ₜ[ℂ] b)} = ⊤ := by sorry
end OMA.S_mo_213051
