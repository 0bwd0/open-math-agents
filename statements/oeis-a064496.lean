import Mathlib

/-! # A064496: least multiplier for primes of the form 8m+1
https://oeis.org/A064496
-/
namespace OMA.S_oeis_a064496

/-- A007519 with its first term at index zero. -/
noncomputable def primeTerm (n : ℕ) := Nat.nth (fun p => Nat.Prime p ∧ p % 8 = 1) n

theorem main : ∀ n : ℕ, let p := primeTerm n; let k := if p % 3 = 2 then 7 else 11; IsLeast {t : ℕ | (t*p+1)%12 = 0} k ∧ (k = 7 → ∃ a b c : ℕ, 0 < a ∧ 0 < b ∧ 0 < c ∧ 4*a*b*c = p*(b*c+a*c+a*b)) := by sorry
end OMA.S_oeis_a064496
