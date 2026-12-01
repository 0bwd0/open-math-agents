import Mathlib

/-! # Exactness on pullback of sheaves
https://mathoverflow.net/questions/123348

Affine formulation: a surjection of coordinate rings cuts out a closed subvariety.
Restriction of scalars gives the direct image, and extension of scalars gives
pullback. We test the proposed left exactness even for a free sheaf on the
closed subvariety (in particular a locally free sheaf).
-/
namespace OMA.S_mo_123348

theorem main : ∀ (k R S : Type) [Field k] [CommRing R] [IsDomain R]
    [CommRing S] [IsDomain S] [Algebra k R] [Algebra.FiniteType k R]
    [Algebra R S], Function.Surjective (algebraMap R S) →
    ∀ (A B C : Type) [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    [Module R A] [Module R B] [Module R C] [Module S C] [IsScalarTower R S C]
    [Module.Finite R A] [Module.Finite R B] [Module.Finite S C] [Module.Free S C]
    (f : A →ₗ[R] B) (g : B →ₗ[R] C), Function.Injective f →
    Function.Exact f g → Function.Surjective g → Function.Injective (f.lTensor S) := by sorry

end OMA.S_mo_123348
