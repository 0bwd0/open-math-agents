import OMAStatements.S_oeis_a330077

/-!
Reduction oeis-a330077.R1.

The claim `H n < card (divisors n)` for every `n > 5040` is the Erdos-Nicolas conjecture,
which is open, so it is split at `n = 20000`:

* `H1` covers the finite, computationally checkable range `5040 < n <= 20000`.  A direct
  rational computation over the divisor sets shows that the only `n` with
  `H n >= card (divisors n)` are 12, 24, 60, 120, 180, 240, 360, 420, 720, 840, 1260, 1680,
  2520 and 5040, all of them at most 5040, so `H1` is true and its proof is purely finite.
  Computed numerators of `H` for `n = 1..12` are 0, 1, 1, 11, 1, 197, 1, 67, 19, 727, 1,
  24593, matching the OEIS data of A330077, so the formal definition `H` is faithful.
* `H2` is the remaining open analytic range `n > 20000`.

`main` is the immediate case split on `n <= 20000`.
-/

namespace OMA.R_oeis_a330077_R1

open OMA.S_oeis_a330077

/-- The inequality `H n < card (divisors n)` on the bounded range `5040 < n <= 20000`
(finitely many cases, decidable by rational arithmetic). -/
def H1 : Prop := ∀ n : ℕ, 5040 < n → n ≤ 20000 → H n < ((n.divisors.card : ℕ) : ℚ)

/-- The inequality `H n < card (divisors n)` on the remaining range `n > 20000`
(the open Erdos-Nicolas part). -/
def H2 : Prop := ∀ n : ℕ, 20000 < n → H n < ((n.divisors.card : ℕ) : ℚ)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a330077.main := by
  intro h1 h2 n hn
  by_cases h : n ≤ 20000
  · exact h1 n hn h
  · exact h2 n (by omega)

end OMA.R_oeis_a330077_R1
