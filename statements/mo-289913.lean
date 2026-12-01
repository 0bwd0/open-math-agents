import Mathlib

/-! # Submanifold of a hyperkähler manifold which is 'Lagrangian' for all three forms

Source: https://mathoverflow.net/questions/289913

Pointwise formulation: `E` is the ambient tangent space at a putative point of the
submanifold, with its orthogonal quaternionic structures. There is no tangent
plane whose restriction and whose normal plane's restriction of each form vanish
in positive ambient dimension.
-/
namespace OMA.S_mo_289913

 open scoped InnerProductSpace

def VanishesOn {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (A : E ≃ₗᵢ[ℝ] E) (P : Submodule ℝ E) : Prop :=
  ∀ x ∈ P, ∀ y ∈ P, inner ℝ (A x) y = 0

theorem main : ∀ (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] (I J K : E ≃ₗᵢ[ℝ] E),
    (∀ x, I (I x) = -x) → (∀ x, J (J x) = -x) → (∀ x, K (K x) = -x) →
    (∀ x, I (J x) = K x) → ¬ ∃ P : Submodule ℝ E,
      (VanishesOn I P ∧ VanishesOn J P ∧ VanishesOn K P) ∧
      (VanishesOn I Pᗮ ∧ VanishesOn J Pᗮ ∧ VanishesOn K Pᗮ) := by sorry

end OMA.S_mo_289913
