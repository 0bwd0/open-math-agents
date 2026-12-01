import Mathlib

/-! # Pushforward of structure sheaf on quotient surface singularity
https://mathoverflow.net/questions/307279

The action on the plane is specified contravariantly on its coordinate ring:
each transformed coordinate is a homogeneous linear form. The quotient is
Spec of the invariant subalgebra, and the pushforward corresponds to the
polynomial ring as a module over it. A module retraction of the natural
inclusion therefore gives the sheaf direct summand.
-/
namespace OMA.S_mo_307279

abbrev Plane := MvPolynomial (Fin 2) ℂ

theorem main : ∀ (G : Type) [Group G] [Finite G] [Nontrivial G]
    [MulSemiringAction G Plane] [SMulCommClass G ℂ Plane] [FaithfulSMul G Plane],
    (∀ (g : G) (i : Fin 2), ∃ a : Fin 2 → ℂ,
      g • (MvPolynomial.X i : Plane) = ∑ j, a j • MvPolynomial.X j) →
    let R := FixedPoints.subalgebra ℂ Plane G
    ∃ p : Plane →ₗ[R] R, ∀ r : R, p (r : Plane) = r := by sorry

end OMA.S_mo_307279
