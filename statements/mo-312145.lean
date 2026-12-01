import Mathlib

/-! # Can one characterize power series that have polynomial inverses?
Source: https://mathoverflow.net/questions/312145
-/
namespace OMA.S_mo_312145

/-- The coefficients obey a finite constant-coefficient recurrence starting at index one,
with missing (negative-index) terms taken to be zero. -/
theorem main : ∀ (A : Type*) [CommRing A] (f : PowerSeries A),
    (∃ p : Polynomial A, (p : PowerSeries A) * f = 1) ↔
    IsUnit (PowerSeries.coeff 0 f) ∧ ∃ (d : ℕ) (c : ℕ → A),
      (∀ k, d ≤ k → c k = 0) ∧ ∀ n : ℕ,
        PowerSeries.coeff (n+1) f = ∑ k ∈ Finset.range (n+1), c k * PowerSeries.coeff (n-k) f := by sorry

end OMA.S_mo_312145
