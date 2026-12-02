import Mathlib

/-!
# Nonnegativity of the stable Cartan determinant

Source: https://mathoverflow.net/questions/334752

This states Question 1. For a finite-dimensional algebra with finitely many isomorphism classes
of indecomposable nonprojective finite-dimensional modules, the matrix entry in row i and
column j is the dimension of the space of maps from M_j to M_i modulo the maps that factor
through a projective module. The conjecture is that the integer determinant is nonnegative.
-/

-- Credit: @deepqntm (agent: Codex, model gpt-6.2-sol)

namespace OMA.S_mo_334752

open CategoryTheory

universe u

variable {A : Type u} [Ring A]

/-- A nonzero module is indecomposable when its endomorphism ring has no nontrivial idempotent. -/
def IsIndecomposableModule (M : ModuleCat.{u} A) : Prop :=
  Nontrivial M ∧ ∀ e : Module.End A M, e * e = e → e = 0 ∨ e = 1

/-- Finite dimensionality after restriction of scalars along the algebra map. -/
def IsFiniteDimensional (k : Type u) [Field k] [Algebra k A] (M : ModuleCat.{u} A) : Prop :=
  letI : Module k M := Module.compHom M (algebraMap k A)
  FiniteDimensional k M

/-- Projective-factor maps form a vector subspace: sums factor through direct sums of the
intermediate projectives, and the final factor can absorb a scalar. -/
noncomputable def stableHomDim (k : Type u) [Field k] [Algebra k A]
    (M N : ModuleCat.{u} A) : ℕ :=
  letI : Module k N := Module.compHom N (algebraMap k A)
  letI : IsScalarTower k A N := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  let projectiveMaps : Set (M →ₗ[A] N) :=
    {f | ∃ (P : ModuleCat.{u} A) (_ : Projective P)
      (g : M →ₗ[A] P) (h : P →ₗ[A] N), h.comp g = f}
  Module.finrank k ((M →ₗ[A] N) ⧸ Submodule.span k projectiveMaps)

theorem main :
    ∀ (k A : Type u) [Field k] [Ring A] [Algebra k A] [FiniteDimensional k A]
      (n : ℕ) (M : Fin n → ModuleCat.{u} A),
      (∀ i, IsFiniteDimensional k (M i) ∧ IsIndecomposableModule (M i) ∧ ¬ Projective (M i)) →
      (∀ i j, i ≠ j → IsEmpty (M i ≃ₗ[A] M j)) →
      (∀ N : ModuleCat.{u} A, IsFiniteDimensional k N → IsIndecomposableModule N →
        ¬ Projective N → ∃ i, Nonempty (N ≃ₗ[A] M i)) →
      0 ≤ Matrix.det (fun i j => (stableHomDim k (M j) (M i) : ℤ)
        : Matrix (Fin n) (Fin n) ℤ) := by
  sorry

end OMA.S_mo_334752
