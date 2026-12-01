import Mathlib

/-! # Does homotopy equivalence between deformations of cochain complexes imply gauge equivalence?
https://mathoverflow.net/questions/449465

Test the proposed implication on complexes with one copy of the field in each
of degrees zero and one. Every differential (and every perturbation) is then
one scalar, and the square-zero equation is automatic. After tensoring with
the maximal ideal, the two nonzero terms are both the ideal itself.
-/
namespace OMA.S_mo_449465

abbrev M (A : Type) [CommRing A] [IsLocalRing A] := IsLocalRing.maximalIdeal A

def diff {A : Type} [CommRing A] [IsLocalRing A] (r : A) : M A →ₗ[A] M A := r • LinearMap.id

/-- The two chain map equations and the four components of the inverse-up-to-homotopy equations. -/
def HE {A : Type} [CommRing A] [IsLocalRing A] (r s : A) : Prop :=
  ∃ f₀ f₁ g₀ g₁ h j : M A →ₗ[A] M A,
    f₁.comp (diff r) = (diff s).comp f₀ ∧
    g₁.comp (diff s) = (diff r).comp g₀ ∧
    g₀.comp f₀ - LinearMap.id = h.comp (diff r) ∧
    g₁.comp f₁ - LinearMap.id = (diff r).comp h ∧
    f₀.comp g₀ - LinearMap.id = j.comp (diff s) ∧
    f₁.comp g₁ - LinearMap.id = (diff s).comp j

/-- In characteristic zero exp and log identify the nilpotent ideal and
principal units. The two degree components of a gauge change are thus
multiplication by principal units. Use the intertwining equation on the ideal. -/
theorem main : ∀ (k A : Type) [Field k] [CharZero k] [CommRing A] [Algebra k A]
    [IsLocalRing A] [IsArtinianRing A] (d : k) (e n : M A),
    HE (algebraMap k A d + e) (algebraMap k A d + n) →
    ∃ a b : M A, ∀ x : M A,
      (1 + (b : A)) * (algebraMap k A d + e) * x =
      (algebraMap k A d + n) * (1 + (a : A)) * x := by sorry
end OMA.S_mo_449465
