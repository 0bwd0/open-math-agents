import Mathlib

namespace OMA.S_mo_156686

/-- Source: https://mathoverflow.net/questions/156686
If the residue-field quotient R/I is identified with k, the quotient map
followed by this identification is a surjective ring homomorphism R→k with
kernel I. Restriction of scalars along this map is the R-module structure
asked about. Existence of the residue-field identification at a particular
scheme point is not formalized. -/
theorem main : ∀ (R K : Type) [CommRing R] [Field K] (I : Ideal R)
    (e : R ⧸ I ≃+* K), ∃ ρ : R →+* K,
      (∀ r, ρ r = 0 ↔ r ∈ I) ∧ Function.Surjective ρ := by
  sorry

end OMA.S_mo_156686