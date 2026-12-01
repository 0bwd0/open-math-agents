import Mathlib

/-! # Quotient of quasi-isomorphic nonpositively graded cdga's
https://mathoverflow.net/questions/314916

Test the proposed implication on the one-generator Koszul cdga K(t) = R ⊕ Re,
|e| = -1, e² = 0, d(ae) = ta, mapping by projection to R/(t) in degree zero.
For a maximal ideal I containing t the graded maximal ideal is I ⊕ Re;
its square is I² ⊕ Ie. The target ideal is the image of I.
-/
namespace OMA.S_mo_314916

abbrev principal {R : Type} [CommRing R] (t : R) := Ideal.span ({t} : Set R)

/-- Quasi-isomorphism test for a projection from a two-term complex
M --d--> S to T concentrated in degree zero. The first condition is H⁻¹ = 0;
the remaining conditions say that S/im d maps isomorphically to T. -/
def ProjectionQI {M S T : Type} [Zero S] [Zero T] (d : M → S) (f : S → T) : Prop :=
  Function.Injective d ∧ Function.Surjective f ∧ ∀ x, f x = 0 ↔ x ∈ Set.range d

abbrev imageIdeal {R : Type} [CommRing R] (t : R) (I : Ideal R) :=
  I.map (Ideal.Quotient.mk (principal t))

/-- Does the assertion hold even for Koszul projections? The maps on the
squared-ideal quotients are specified on all representatives. -/
theorem main : ∀ (R : Type) [CommRing R] (t : R) (I : Ideal R),
    I.IsMaximal → t ∈ I → (imageIdeal t I).IsMaximal →
    ProjectionQI (fun a : R => t * a) (Ideal.Quotient.mk (principal t)) →
    ∀ (d : R ⧸ I → R ⧸ I ^ 2)
      (f : R ⧸ I ^ 2 → (R ⧸ principal t) ⧸ (imageIdeal t I) ^ 2),
      (∀ a, d (Ideal.Quotient.mk I a) = Ideal.Quotient.mk (I ^ 2) (t * a)) →
      (∀ a, f (Ideal.Quotient.mk (I ^ 2) a) =
        Ideal.Quotient.mk ((imageIdeal t I) ^ 2) (Ideal.Quotient.mk (principal t) a)) →
      ProjectionQI d f := by sorry
end OMA.S_mo_314916
