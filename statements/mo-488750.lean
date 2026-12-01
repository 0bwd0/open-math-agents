import Mathlib

/-! # On a shifted sum involving omega function
https://mathoverflow.net/questions/488750 -/
namespace OMA.S_mo_488750
open Finset

theorem main : ∀ x : ℕ, 2 ≤ x →
    (∑ p ∈ (Icc 2 x).filter Nat.Prime,
      (2 : ℝ) ^ (p+2).primeFactors.card * Real.sqrt (p+2) * Real.log p) ≤
    (x+2) * (1 + Real.log (x+2)) * Real.sqrt (x+2) * Real.log x := by sorry

end OMA.S_mo_488750
