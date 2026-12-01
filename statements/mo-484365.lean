import Mathlib

/-! # When we can say that `soc(R) = m^n`?
https://mathoverflow.net/questions/484365
-/
namespace OMA.S_mo_484365

theorem main : ∀ (R : Type*) [CommRing R] [IsArtinianRing R] [IsLocalRing R]
    (n : ℕ), let m := IsLocalRing.maximalIdeal R
    m ^ (n + 1) = ⊥ →
    ((⊥ : Ideal R).colon (m : Set R) = m ^ n ↔
      ∀ I : Ideal R, I ≠ ⊥ → ∃ z : R, z ∈ I ∧ z ∈ m ^ n ∧ z ≠ 0) := by
  sorry

end OMA.S_mo_484365
