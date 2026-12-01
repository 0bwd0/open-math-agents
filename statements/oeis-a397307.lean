import Mathlib

/-! # A397307: Number of primes of the form n - 2^k, where k >= 1
Source: https://oeis.org/A397307

The sequence-definition problem asks for a count for every n. Its historical
remark about A039669 motivates excluding k = 0; it does not assert an Erdos
conjecture. We include the corresponding description of the exceptional odd
integers, i.e. the odd integers with no prime-plus-power representation.
-/
namespace OMA.S_oeis_a397307

def a397307 (n : ℕ) : ℕ :=
  (((Finset.Icc 1 n).filter (fun k => Nat.Prime (n - 2 ^ k))).image (fun k => n - 2 ^ k)).card

theorem main : (∀ n : ℕ, a397307 n = Set.ncard {p : ℕ | Nat.Prime p ∧ ∃ k : ℕ, 0 < k ∧ p + 2 ^ k = n}) ∧
    {n : ℕ | Odd n ∧ a397307 n = 0} = {n : ℕ | Odd n ∧ ¬ ∃ p k : ℕ, Nat.Prime p ∧ 0 < k ∧ n = p + 2 ^ k} := by sorry

end OMA.S_oeis_a397307
