import Mathlib
/-! # Formally unramified morphisms and open diagonals
https://mathoverflow.net/questions/292503
-/
namespace OMA.S_mo_292503
open AlgebraicGeometry
/-- Multiplication on the tensor square is dual to the affine diagonal. -/
theorem main : ∀ (R S : Type) [CommRing R] [CommRing S] [Algebra R S]
    [Algebra.EssFiniteType R S] [Algebra.FormallyUnramified R S],
    IsOpenImmersion (Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.lmul' (S := S) R).toRingHom)) := by sorry
end OMA.S_mo_292503
