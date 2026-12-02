import OMAReductions.R_mse_5049175_R1_H2_R1

-- Credit: @thesky1231
/-!
# Removing the fourth and fifth Faulhaber polynomials

For minima four and five the remaining irreducible quadratic factor has
a positive root. A uniform zero-free interval for higher power sums
excludes this factor. Both index orders are included.
-/

namespace OMA.R_mse_5049175_R1_H2_R1_H2_R1

open OMA.S_mse_5049175

/-- The gcd upper bound with one index equal to 4 or 5. -/
def H1 : Prop := ∀ n m : ℕ, (min n m = 4 ∨ min n m = 5) → n ≠ m →
    gcd (f n) (f m) ∣
      (if Odd n ∧ Odd m then f 3 else if Even n ∧ Even m then f 2 else f 1)

/-- Only indices at least six remain, with the known exception (9,10). -/
def H2 : Prop := ∀ n m : ℕ, 5 < n → 5 < m → n ≠ m →
    ¬ (n=9 ∧ m=10) → ¬ (n=10 ∧ m=9) → gcd (f n) (f m) ∣
      (if Odd n ∧ Odd m then f 3 else if Even n ∧ Even m then f 2 else f 1)

theorem main : H1 → H2 → OMA.R_mse_5049175_R1_H2_R1.H2 := by
  intro low high n m hn hm hne h9 h10
  by_cases h : min n m = 4 ∨ min n m = 5
  · exact low n m h hne
  · exact high n m (by omega) (by omega) hne h9 h10

end OMA.R_mse_5049175_R1_H2_R1_H2_R1
