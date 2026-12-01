import Mathlib
/-! # An example of the “occasional” Laurent phenomenon
https://mathoverflow.net/questions/202036

Use the cycle-counting polynomials of permutations (rising factorials).
In the insertion code of a permutation, step i either starts a new cycle
(choice zero, weight X) or inserts the new letter after one of i letters.
Thus the polynomial-weighted number of codes is the product of the
single-step enumerators X+i. The initial pair is 1,X.
-/
namespace OMA.S_mo_202036
open Polynomial

theorem main : ∃ P : ℕ → ℤ[X], P 0 = 1 ∧ P 1 = X ∧
    (∀ n, P n = ∏ i ∈ Finset.range n, (X + (i : ℤ[X]))) ∧
    (∀ n, P n * P (n+2) = P (n+1) * (P (n+1) + P n)) := by sorry
end OMA.S_mo_202036
