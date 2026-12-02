import OMAStatements.S_oeis_a290844
import Mathlib

open OMA.S_oeis_a290844

namespace OMA.R_oeis_a290844_R1

-- Reduction of A290844 (Erdos conjecture: sum_{i=1..n} i^k = (n+1)^k only for (n,k)=(2,1)).

/-- The linear case `k = 1`: the only `n >= 1` with `1 + 2 + ... + n = n + 1` is `n = 2`.
This is elementary (a quadratic identity) and is proved in the step `H1`. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n → (∑ i ∈ Finset.Icc 1 n, i) = n + 1 → n = 2

/-- The core case `k >= 2` of the conjecture: for no `n >= 1` and `k >= 2` do we have
`sum_{i=1..n} i^k = (n+1)^k`. This is the open part (growth of power sums). -/
def H2 : Prop :=
  ∀ n k : ℕ, 1 ≤ n → 2 ≤ k →
    (∑ i ∈ Finset.Icc 1 n, i ^ k) = (n + 1) ^ k → n = 2 ∧ k = 1

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a290844.main := by
  intro h1 h2 n k hn hk hsum
  rcases eq_or_lt_of_le hk with hk1 | hk2
  · rw [← hk1] at hsum
    simp only [Nat.pow_one] at hsum
    exact ⟨h1 n hn hsum, hk1.symm⟩
  · exact h2 n k hn hk2 hsum

end OMA.R_oeis_a290844_R1
