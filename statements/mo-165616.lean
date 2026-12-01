import Mathlib
/-! # Numbers expressible as sums of prime powers larger than n
https://mathoverflow.net/questions/165616

A prime-counting upper bound, valid also for the totient variant. Take any prime p > n (e.g. the first one). With k primes in (n,2p], k-1 new residue classes can be gained per summand. -/
namespace OMA.S_mo_165616
open Finset
 theorem main : ∀ n p : ℕ, 1 < n → n < p → p.Prime →
    let k := ((Ioc n (2*p)).filter Nat.Prime).card
    2 ≤ k ∧ ∀ t m : ℕ, p-1 ≤ t*(k-1) → 2*p*t ≤ m →
      ∃ l : List ℕ, l.sum = m ∧ ∀ x ∈ l, (n < x ∧ IsPrimePow x) ∧ n ≤ x.totient := by sorry
end OMA.S_mo_165616
