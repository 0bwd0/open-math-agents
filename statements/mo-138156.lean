import Mathlib
/-! # Simple tensor product of modules over algebras
https://mathoverflow.net/questions/138156

A sufficient condition without size restrictions: some element of the first algebra acts as a nonzero rank-one operator.
-/
namespace OMA.S_mo_138156
open scoped TensorProduct
theorem main : ∀ (A B M N : Type*) [Ring A] [Ring B] [Algebra ℂ A] [Algebra ℂ B]
    [AddCommGroup M] [AddCommGroup N] [Module ℂ M] [Module ℂ N] [Module A M] [Module B N]
    [IsScalarTower ℂ A M] [IsScalarTower ℂ B N] [IsSimpleModule A M] [IsSimpleModule B N]
    [Module (A ⊗[ℂ] B) (M ⊗[ℂ] N)],
    (∀ (a : A) (b : B) (m : M) (n : N), (a ⊗ₜ[ℂ] b) • (m ⊗ₜ[ℂ] n) = (a • m) ⊗ₜ[ℂ] (b • n)) →
    (∃ (r : A) (f : M →ₗ[ℂ] ℂ) (u : M), f ≠ 0 ∧ u ≠ 0 ∧ ∀ m, r • m = f m • u) →
    IsSimpleModule (A ⊗[ℂ] B) (M ⊗[ℂ] N) := by sorry
end OMA.S_mo_138156
