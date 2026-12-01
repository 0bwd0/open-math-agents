import Mathlib

/-! # Characterization of algebraic integers providing a prime ideal
Source: https://mathoverflow.net/questions/364927

An exponent-congruence test, with N the absolute ideal norm (lattice index).
Only one representative of each nonzero residue class needs testing.
-/
namespace OMA.S_mo_364927

open NumberField

theorem main : ∀ (K : Type*) [Field K] [NumberField K]
    (a : RingOfIntegers K), IntermediateField.adjoin ℚ {(a : K)} = ⊤ →
    let I := Ideal.span ({a} : Set (RingOfIntegers K))
    let N := Nat.card (RingOfIntegers K ⧸ I)
    I.IsPrime ↔ a = 0 ∨ (2 ≤ N ∧ ∀ b : RingOfIntegers K, ¬ a ∣ b → a ∣ b ^ (N - 1) - 1) := by sorry

end OMA.S_mo_364927
