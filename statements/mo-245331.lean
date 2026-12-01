import Mathlib
/-! # Bott-type projections in C*-algebras
https://mathoverflow.net/questions/245331

The proposed K-theory construction requires the displayed matrix to be an idempotent. The inverse acts by left multiplication on every entry.
-/
namespace OMA.S_mo_245331

def beta {A : Type*} [Ring A] [StarRing A] (a d : A) : Matrix (Fin 2) (Fin 2) A :=
  !![d * (a * star a), d * a; d * star a, d]

theorem main : ∀ (A : Type) [CStarAlgebra A] (a : A) (u : Aˣ),
    (u : A) = a * star a + 1 → IsIdempotentElem (beta a (↑u⁻¹ : A)) := by sorry
end OMA.S_mo_245331
