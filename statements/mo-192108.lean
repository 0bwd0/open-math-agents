import Mathlib

/-! # Projective dimension of ring over its center
Source: https://mathoverflow.net/questions/192108

A sufficient condition is that the center is a field. In fact we prove the
stronger bound zero, expressed by projectivity of the module itself.
-/
namespace OMA.S_mo_192108

theorem main : ∀ (A : Type*) [Ring A], Subring.center A ≠ ⊤ →
    IsField (Subring.center A) → Module.Projective (Subring.center A) A := by sorry

end OMA.S_mo_192108
