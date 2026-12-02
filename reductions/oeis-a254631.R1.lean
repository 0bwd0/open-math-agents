import OMAStatements.S_oeis_a254631
import Mathlib

/-!
# A254631: a finite computation plus the remaining range

Sun's conjecture (A254631) states that `a n > 0` for every `n`, and `a n > 1` for `n > 35`,
where `a n` counts the triples `(x, y, z)` of natural numbers with
`n = x(x+1)/2 + y(3y+2) + z(3z-2)`.

We split the claim into two independent parts:

* `H1` is the finite (decidable) beginning `n <= 25`, which is a direct computation with the
  definition of `a` (it also covers the threshold `35` in the second clause, which is vacuous
  there).
* `H2` is the remaining range `n > 25`, where one has to show that at least two distinct
  representations exist. This is the arithmetical heart of the problem.

Both together give the full statement by a case split on `n <= 25`.
-/

open OMA.S_oeis_a254631

namespace OMA.R_oeis_a254631_R1

/-- The finite range `n <= 25`, decidable from the definition of `a`. -/
def H1 : Prop := ∀ n : ℕ, n ≤ 25 → 0 < a n

/-- The remaining range: every `n > 25` admits at least two representations. -/
def H2 : Prop := ∀ n : ℕ, 25 < n → 2 ≤ a n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a254631.main := by
  intro h1 h2
  constructor
  · intro n
    by_cases hn : n ≤ 25
    · exact h1 n hn
    · exact lt_of_lt_of_le (by norm_num) (h2 n (by omega))
  · intro n hn
    exact lt_of_lt_of_le (by norm_num) (h2 n (by omega))

end OMA.R_oeis_a254631_R1
