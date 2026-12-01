import Mathlib
/-! # Integrals in noncommutative graded algebras which are not necessarily Hopf
https://mathoverflow.net/questions/346395

A sufficient hypothesis is nondegeneracy in the second factor of each complementary-degree multiplication pairing (no restriction on the dimension of the top piece).
-/
namespace OMA.S_mo_346395
theorem main : ∀ (k A : Type*) [Field k] [Ring A] [Algebra k A] [FiniteDimensional k A]
 (G : ℕ → Submodule k A) [GradedAlgebra G], iSup G = ⊤ → G 0 = Submodule.span k {1} →
 ∀ (m : ℕ), G m ≠ ⊥ → (∀ n > m, G n = ⊥) →
 (∀ i ≤ m, ∀ x ∈ G i, x ≠ 0 → ∃ y ∈ G (m-i), y*x ≠ 0) →
 ∀ (I : Submodule k A), (∃ p : A, p ≠ 0 ∧ I = Submodule.span k {p}) →
 (∀ a : A, ∀ x ∈ I, a*x ∈ I) → (∀ a : A, ∀ x ∈ I, x*a ∈ I) → I ≤ G m := by sorry
end OMA.S_mo_346395
