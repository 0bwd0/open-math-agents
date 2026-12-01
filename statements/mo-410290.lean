import Mathlib

/-!
What algebraic condition corresponds to injectivity of a morphism of varieties?
https://mathoverflow.net/questions/410290

Test the elements of the fiber algebras over residue fields: every element must
be either invertible or nilpotent.
-/
namespace OMA.S_mo_410290

theorem main :
    ∀ {B A : Type*} [CommRing B] [CommRing A]
      [Algebra ℂ B] [Algebra ℂ A] [Algebra B A] [IsScalarTower ℂ B A]
      [IsReduced B] [IsReduced A] [Algebra.FiniteType ℂ B] [Algebra.FiniteType ℂ A],
      Function.Injective (PrimeSpectrum.comap (algebraMap B A)) ↔
        ∀ (p : PrimeSpectrum B) (z : p.asIdeal.Fiber A), IsUnit z ∨ IsNilpotent z := by
  sorry

end OMA.S_mo_410290
