import Mathlib
/-! # Effective bounds for Fermat's Last Theorem
https://mathoverflow.net/questions/346973

A lattice-spacing bound: only the common divisor of the two summands' bases and the residue of the third power are needed. -/
namespace OMA.S_mo_346973
theorem main : ∀ a b c n : ℕ, 0 < a → 0 < b → 0 < c → 2 < n → a ≠ b → a ≠ c → b ≠ c → a^n + b^n ≠ c^n →
  let m : ℤ := (Nat.gcd a b : ℤ)^n
  let r : ℤ := (c : ℤ)^n % m
  (if r = 0 then m else min r (m-r)) ≤ |(a:ℤ)^n + (b:ℤ)^n - (c:ℤ)^n| := by sorry
end OMA.S_mo_346973
