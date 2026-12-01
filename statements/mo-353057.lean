import Mathlib
/-! # Prime/irreducible elements in certain (integral) ring extensions
https://mathoverflow.net/questions/353057

In an intermediate ring of an integral tower, if a prime persists at the top
(as in the quoted normalization result), only a reducedness test remains in
the middle. For irreducibles a separate sufficient condition is a retraction
reflecting units. Neither argument depends on the ground field.
-/
namespace OMA.S_mo_353057

theorem main :
    (∀ (A B T : Type*) [CommRing A] [IsDomain A] [CommRing B] [IsDomain B]
      [CommRing T] [IsDomain T] [Algebra A B] [Algebra B T] [Algebra A T]
      [IsScalarTower A B T] [Algebra.IsIntegral B T],
      Function.Injective (algebraMap A B) → Function.Injective (algebraMap B T) →
      ∀ p : A, Prime p → Prime (algebraMap A T p) →
      (Prime (algebraMap A B p) ↔
        (Ideal.span {algebraMap A B p} : Ideal B).IsRadical)) ∧
    (∀ (A B : Type*) [CommRing A] [IsDomain A] [CommRing B] [IsDomain B]
      [Algebra A B] (r : B →+* A), Function.LeftInverse r (algebraMap A B) →
      (∀ b, IsUnit (r b) → IsUnit b) →
      ∀ a : A, Irreducible a → Irreducible (algebraMap A B a)) := by sorry
end OMA.S_mo_353057
