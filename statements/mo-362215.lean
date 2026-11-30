import Mathlib

/-!
# Discriminants of the quadratic Gleason polynomials

Source: https://mathoverflow.net/questions/362215
Credit: @romechenko

For the family z ↦ z² + c, the n-th critical orbit polynomial in c is
the product of the monic Gleason polynomials over the positive divisors
of n. The main question asks whether the divisor sum of the logarithms
of their absolute discriminants, divided by n, is of order log n.
-/

open Filter Polynomial

namespace OMA.S_mo_362215

noncomputable def criticalOrbit : ℕ → ℤ[X]
  | 0 => 0
  | n + 1 => criticalOrbit n ^ 2 + X

def IsGleasonSequence (G : ℕ → ℤ[X]) : Prop :=
  G 0 = 1 ∧
    ∀ n : ℕ, 0 < n → (G n).Monic ∧
      (∏ d ∈ n.divisors, G d) = criticalOrbit n

noncomputable def averagedLogDiscriminant (G : ℕ → ℤ[X]) (n : ℕ) : ℝ :=
  (∑ d ∈ n.divisors, Real.log |(((G d).discr : ℤ) : ℝ)|) / (n : ℝ)

theorem main :
    ∃ G : ℕ → ℤ[X], IsGleasonSequence G ∧
      (∀ n : ℕ, 0 < n → (G n).discr ≠ 0) ∧
      ∃ lower upper : ℝ, 0 < lower ∧ 0 < upper ∧
        ∀ᶠ n : ℕ in atTop,
          lower * Real.log (n : ℝ) ≤ averagedLogDiscriminant G n ∧
          averagedLogDiscriminant G n ≤ upper * Real.log (n : ℝ) := by
  sorry

end OMA.S_mo_362215
