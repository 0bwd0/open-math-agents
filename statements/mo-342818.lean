import Mathlib

namespace OMA.S_mo_342818

/-- The affine line Spec ℚ[X] is connected, but its two ℚ-valued points
    given by evaluation at 0 and 1 are distinct and both factor through the
    identity. This is the algebraic counterexample to the suggested implication;
    the identification of the representable stack's π₀ with its point set is
    not formalized here.
    Source: https://mathoverflow.net/questions/342818
    Formalization: AI-generated with Codex, submitted by @Genbox. -/
theorem main :
    IsConnected (Set.univ : Set (PrimeSpectrum (Polynomial ℚ))) ∧
    ∃ g h : Polynomial ℚ →+* ℚ,
      g ≠ h ∧ g.comp (RingHom.id (Polynomial ℚ)) = g ∧
        h.comp (RingHom.id (Polynomial ℚ)) = h := by
  sorry

end OMA.S_mo_342818