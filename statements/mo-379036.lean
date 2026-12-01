import Mathlib

/-!
# Sections of smooth morphisms over henselian rings
[Source](https://mathoverflow.net/questions/379036)
-/

namespace OMA.S_mo_379036

/-- The ring homomorphism `R / mR →+* S / mS` induced by an `A`-algebra homomorphism
`f : R →ₐ[A] S`, where `m` is the maximal ideal of the local ring `A`. -/
def inducedQuotientMap {A R S : Type} [CommRing A] [IsLocalRing A] [CommRing R] [CommRing S]
    [Algebra A R] [Algebra A S] (f : R →ₐ[A] S) :
    (R ⧸ (IsLocalRing.maximalIdeal A).map (algebraMap A R)) →+*
      (S ⧸ (IsLocalRing.maximalIdeal A).map (algebraMap A S)) :=
  Ideal.quotientMap ((IsLocalRing.maximalIdeal A).map (algebraMap A S)) f.toRingHom
    (Ideal.map_le_iff_le_comap.mpr fun a ha => by
      change f (algebraMap A R a) ∈ (IsLocalRing.maximalIdeal A).map (algebraMap A S)
      rw [f.commutes]
      exact Ideal.mem_map_of_mem (algebraMap A S) ha)

theorem main :
    ∀ (A R S : Type) [CommRing A] [HenselianLocalRing A]
      [CommRing R] [CommRing S] [Algebra A R] [Algebra A S]
      [Algebra.FiniteType A R] [Algebra.FiniteType A S]
      (f : R →ₐ[A] S),
      f.toRingHom.Smooth →
      (∃ g₀ : (S ⧸ (IsLocalRing.maximalIdeal A).map (algebraMap A S)) →+*
          (R ⧸ (IsLocalRing.maximalIdeal A).map (algebraMap A R)),
        g₀.comp (inducedQuotientMap f) = RingHom.id _) →
      ∃ g : S →ₐ[A] R, g.comp f = AlgHom.id A R := by
  sorry

end OMA.S_mo_379036
