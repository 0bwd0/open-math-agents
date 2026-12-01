import Mathlib

/-! # A131396: Positions of n-th positive integer in A131394, minus 1.
https://oeis.org/A131396

We state the implication uniformly for integer permutations starting at zero.
After the initial zero, position k+1 contributes k to the corresponding sign sequence.
-/
namespace OMA.S_oeis_a131396

noncomputable def posPositions (a : ℕ → ℤ) : ℕ → ℕ :=
  Nat.nth (fun k => 0 < a (k+1))

noncomputable def negPositions (a : ℕ → ℤ) : ℕ → ℕ :=
  Nat.nth (fun k => a (k+1) < 0)

theorem main : ∀ a : ℕ → ℤ, a 0 = 0 → Function.Bijective a →
    Set.range (posPositions a) = (Set.range (negPositions a))ᶜ := by sorry

end OMA.S_oeis_a131396
