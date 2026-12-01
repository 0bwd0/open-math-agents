import Mathlib

/-! # A power-norm criterion for the spectral gap of a Hilbert space operator
https://mathoverflow.net/questions/468368 -/

namespace OMA.S_mo_468368

theorem main : ∀ (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [Nontrivial H] (A : H →L[ℂ] H),
    0 < ‖A‖ - (spectralRadius ℂ A).toReal ↔ ∃ n : ℕ, 0 < n ∧ ‖A ^ n‖ < ‖A‖ ^ n := by sorry

end OMA.S_mo_468368
