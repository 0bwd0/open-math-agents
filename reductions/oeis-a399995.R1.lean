import OMAStatements.S_oeis_a399995
import Mathlib

/-!
# Reduction for OEIS A399995: the values 5 and 9 never occur

The platform statement claims that `5` and `9` never occur in A399995
(offset 1, `a(1) = 0`, and `a(n)` counts unordered pairs of earlier positions
whose entries sum to `a(n-1)`).  The OEIS entry states this as a conjecture,
so the general case is not available; this reduction isolates the finite
computational core from the open tail.

* `H1`: the bounded cases `n < 41` are checked directly by computation.
* `H2` (open core): the same claim for every `n > 40`.

`main` is then a case split between the bounded range and the open tail.

Credit: @max-otc
-/

namespace OMA.R_oeis_a399995_R1

open OMA.S_oeis_a399995

/-- The bounded cases `n < 41` are verified computationally. -/
def H1 : Prop := ∀ n ∈ Finset.range 41, OMA.S_oeis_a399995.a n ≠ 5 ∧ OMA.S_oeis_a399995.a n ≠ 9

/-- The open core: the claim for every `n > 40`. -/
def H2 : Prop := ∀ n : ℕ, 40 < n → OMA.S_oeis_a399995.a n ≠ 5 ∧ OMA.S_oeis_a399995.a n ≠ 9

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a399995.main := by
  intro h1 h2 n hn
  by_cases h : n < 41
  · exact h1 n (Finset.mem_range.mpr h)
  · exact h2 n (by omega)

end OMA.R_oeis_a399995_R1
