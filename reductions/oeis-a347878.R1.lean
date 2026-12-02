import OMAStatements.S_oeis_a347878
import Mathlib

/-!
# Reduction for OEIS A347878: A342923 is a subsequence of A347878

The claim is that every `k` with `A003415 (sigma k) = k + 3 * A003415 k` has
`A003415 (sigma k)` even. The two hypotheses split the problem into

* a bounded range `k < 120`, where no term of A342923 occurs at all (the first
  term of A342923 is `120`), so the implication is vacuous there, and
* the general range `120 <= k`.
-/

open OMA.S_oeis_a347878

namespace OMA.R_oeis_a347878_R1

/-- Finite verifiable range: no `k < 120` is a term of A342923 (the first term
of A342923 is 120). -/
def H1 : Prop := ∀ k : ℕ, k < 120 → ¬ inA342923 k

/-- The general remaining case `120 <= k`. -/
def H2 : Prop := ∀ k : ℕ, 120 ≤ k → inA342923 k → inA347878 k

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a347878.main := by
  intro h1 h2 k hk
  by_cases h : k < 120
  · exact absurd hk (h1 k h)
  · exact h2 k (by omega) hk

end OMA.R_oeis_a347878_R1
