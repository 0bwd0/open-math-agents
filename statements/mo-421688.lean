import Mathlib

/-! # Finding when a certain product in a cyclotomic field is equal to one
https://mathoverflow.net/questions/421688

An arithmetic test on the exponents using divisibility in the rational polynomial ring.
-/
namespace OMA.S_mo_421688
open Polynomial
noncomputable def P {m : ℕ} (a : Fin m → ℤ) : ℚ[X] :=
  ∏ k : Fin m, (1 + X ^ (k : ℕ)) ^ (a k).toNat

theorem main : ∀ (m : ℕ), 2 ≤ m → ∀ (a : Fin m → ℤ), (∑ k, a k) = 0 →
    ((∏ k : Fin m, (1 + Complex.exp (2 * Real.pi * Complex.I / m) ^ (k : ℕ)) ^ a k) = 1 ↔
      (¬ cyclotomic m ℚ ∣ P (-a)) ∧ cyclotomic m ℚ ∣ (P a - P (-a))) := by sorry
end OMA.S_mo_421688
