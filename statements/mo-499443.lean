import Mathlib

/-!
# A natural metric on commutative rings
https://mathoverflow.net/questions/499443

Finite-distance components are detected by reduction modulo the nilradical:
for elements in any commutative ring, and for ideals in a Noetherian ring.
The index n in the infima is the vanishing exponent minus one.
-/
namespace OMA.S_mo_499443

noncomputable def de {R : Type*} [CommRing R] (x y : R) : WithTop ℕ :=
  ⨅ n : {n : ℕ // (x-y)^(n+1) = 0}, (n.val : WithTop ℕ)

noncomputable def di {R : Type*} [CommRing R] (I J : Ideal R) : WithTop ℕ :=
  ⨅ n : {n : ℕ // ∃ K : Ideal R, I ⊔ K = J ⊔ K ∧ K^(n+1) = 0}, (n.val : WithTop ℕ)

theorem main : ∀ (R : Type*) [CommRing R],
    (∀ x y : R, de x y < ⊤ ↔ Ideal.Quotient.mk (nilradical R) x = Ideal.Quotient.mk (nilradical R) y) ∧
    (∀ [IsNoetherianRing R] (I J : Ideal R), di I J < ⊤ ↔ I ⊔ nilradical R = J ⊔ nilradical R) := by sorry

end OMA.S_mo_499443
