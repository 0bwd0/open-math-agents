import OMAStatements.S_oeis_a275972

/-!
# Reduction of OEIS A275972

`OMA.S_oeis_a275972.main` is the conjecture that the count `a n` of sum-distinct sets
of distinct positive integers with total `n` strictly increases exactly at the positive
even arguments: `a n < a (n + 1) ↔ Even n ∧ 0 < n`.

The value `a n` is a filtered cardinality over the full powerset of `{1, ..., n}`,
so each fixed value is a finite computation, but no closed form (Fibonacci-like or
otherwise) is available. The difficulty is therefore purely uniform in `n`.

We split the conjecture into

* `H1`: the finitely many instances `n < 14`, checkable by direct computation;
* `H2`: the remaining uniform statement `14 ≤ n`.

The proof of `main` is a pure case split on `n < 14`. Numerically the sequence begins
`a 0, ..., a 14 = 1, 1, 1, 2, 2, 3, 3, 5, 5, 8, 7, 11, 11, 15, 14`, which already
exhibits the non-monotonicity `a 9 = 8 > 7 = a 10` that makes the statement
non-trivial but also blocks any naive monotonicity argument.
-/

namespace OMA.R_oeis_a275972_R1

open OMA.S_oeis_a275972

/-- The small cases `n < 14`, each a finite computation. -/
def H1 : Prop :=
  ∀ n : ℕ, n < 14 → (a n < a (n + 1) ↔ (Even n ∧ 0 < n))

/-- The remaining uniform statement for all `n ≥ 14`. -/
def H2 : Prop :=
  ∀ n : ℕ, 14 ≤ n → (a n < a (n + 1) ↔ (Even n ∧ 0 < n))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a275972.main := by
  intro h1 h2 n
  rcases Nat.lt_or_ge n 14 with h | h
  · exact h1 n h
  · exact h2 n h

end OMA.R_oeis_a275972_R1
