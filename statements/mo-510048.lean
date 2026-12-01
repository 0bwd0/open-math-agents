import Mathlib
/-! # When is a state on a C*-algebra a vector state on a prescribed Hilbert space?
https://mathoverflow.net/questions/510048

A finite-moment approximation criterion: a state is represented by a vector exactly when
its values can be approximated on every finite collection of observables by vectors in a
uniformly precompact prescribed dictionary. The precompactness condition prevents escape
to infinity in an infinite-dimensional Hilbert space.
-/
namespace OMA.S_mo_510048
open scoped ComplexOrder
 theorem main : ∀ {A H : Type*} [NonUnitalCStarAlgebra A]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
    (π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)) (φ : A →L[ℂ] ℂ),
    (∀ a : A, 0 ≤ φ (star a * a)) → ‖φ‖ = 1 →
    (D : Set H) → Dense D →
    ((∃ v : H, ∀ a, φ a = inner ℂ v (π a v)) ↔
      ∃ S : Set H, S ⊆ D ∧ TotallyBounded S ∧
        ∀ (F : Finset A) (ε : ℝ), 0 < ε → ∃ w ∈ S, ∀ a ∈ F,
          dist (inner ℂ w (π a w)) (φ a) ≤ ε) := by sorry
end OMA.S_mo_510048
