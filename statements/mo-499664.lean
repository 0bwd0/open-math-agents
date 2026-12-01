import Mathlib
/-! # Algebraic structure, defined by its own automorphism group
https://mathoverflow.net/questions/499664

An example is the class of additive cyclic groups of prime order, represented by their standard models.
-/
namespace OMA.S_mo_499664

theorem main : ∀ (p q : ℕ) [Fact p.Prime] [Fact q.Prime],
    Nonempty (AddAut (ZMod p) ≃+ AddAut (ZMod q)) →
    Nonempty (ZMod p ≃+ ZMod q) := by sorry

end OMA.S_mo_499664
