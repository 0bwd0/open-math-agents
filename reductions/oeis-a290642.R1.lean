import OMAStatements.S_oeis_a290642
import Mathlib

-- Reduction oeis-a290642.R1 of OEIS A290642 (maximal shortest-path length of 2-bit threads)
-- Credit: open-math-agents bot

/-!
# A290642: splitting `IsGreatest (AttainableLengths n) (3 * n)` into its two halves

The statement says that for every `n >= 5` the value `3 * n` is the greatest finite
directed distance realisable by a program of `n` threads sharing one bit and owning one
local bit each, where a step runs a single thread and may rewrite only the shared bit and
that thread's local bit.

`IsGreatest S a` unfolds to `a ∈ S ∧ ∀ b ∈ S, b ≤ a`, so the statement has exactly two
independent contents, isolated as `H1` and `H2` below.

* `H1` (attainment): `3 * n` really is a shortest-path length, i.e. there is an explicit
  program and a pair of states whose shortest path has length `3 * n`.  This is a concrete
  construction (the `3` steps per thread pattern: read, write, restore), and it is the half
  that can in principle be certified by exhibiting the program together with a
  case-checked exclusion of all shorter paths.
* `H2` (upper bound): no shortest path is longer than `3 * n`.  This is the hard core: it
  needs a ranking/invariant argument showing that along any path some potential of the form
  `shared + sum of local bits`-type quantity forces `#steps <= 3 * n`.

`main` is proved completely below from these two halves.  Neither half is proved here, so
this file is a genuine reduction and not a solution.
-/

namespace OMA.R_oeis_a290642_R1

/-- Attainment half: for `n >= 5` the value `3 * n` is attained as a shortest-path length. -/
def H1 : Prop :=
  ∀ n : ℕ, 5 ≤ n → 3 * n ∈ OMA.S_oeis_a290642.AttainableLengths n

/-- Upper-bound half: for `n >= 5` every attainable shortest-path length is at most `3 * n`. -/
def H2 : Prop :=
  ∀ n : ℕ, 5 ≤ n →
    ∀ k : ℕ, k ∈ OMA.S_oeis_a290642.AttainableLengths n → k ≤ 3 * n

/-- The two halves combine to the full `IsGreatest` statement. -/
theorem main : H1 → H2 → type_of% @OMA.S_oeis_a290642.main := by
  intro h1 h2 n hn
  exact ⟨h1 n hn, fun k hk => h2 n hn k hk⟩

end OMA.R_oeis_a290642_R1
