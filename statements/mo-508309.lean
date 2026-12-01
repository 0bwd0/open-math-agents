import Mathlib
/-! # The digits of 1/P(n) in base n+m
https://mathoverflow.net/questions/508309

The reduced generalization, pointwise. The ceiling inequality is cleared of its positive denominator. -/
namespace OMA.S_mo_508309
def coeff (k m j t : ℕ) := k.choose (j-1-t) * m^(k-(j-1)+t)
theorem main : ∀ n k m j : ℕ, 0 < n → 0 < m → 0 < j → j < k →
    ((∑ t ∈ Finset.range j, (coeff k m j t : ℚ) / (n:ℚ)^(t+1)) < 1 ↔
    ∃ a : ℕ, 0 < a ∧ coeff k m j 0 + a ≤ n ∧ m*(j-1) ≤ a*(k-(j-1)+1)) := by sorry
end OMA.S_mo_508309
