import Mathlib
/-! # A character sum estimate
https://mathoverflow.net/questions/326444 -/
namespace OMA.S_mo_326444

def chi (n : ℕ) : ℤ := if n % 4 = 1 then 1 else if n % 4 = 3 then -1 else 0

theorem main : ∀ (k : ℕ), 0 < k → ∀ (Y : ℝ), 0 ≤ Y →
  |∑ n ∈ Finset.Icc 1 ⌊Y⌋₊, chi n * (if n.Coprime k then 1 else 0)| ≤ (k.divisors.card : ℤ) := by sorry
end OMA.S_mo_326444
