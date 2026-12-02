import OMAStatements.S_oeis_a267826
import Mathlib

-- Reduction oeis-a267826.R1 of A267826 (Zhi-Wei Sun) — numbers not of the form
-- w^3 + 2*x^3 + 3*y^3 + 4*z^3.

/-!
# A267826: splitting the finite computational check from the infinite tail

The conjecture of Zhi-Wei Sun in A267826 has two logically different halves:

* `H1` is a purely finite statement: among `n ≤ 41405` exactly `122` numbers are not
  representable as `w^3 + 2x^3 + 3y^3 + 4z^3`, and `41405` is one of them.  It is in
  principle decidable by exhaustive search, with the a-priori bounds
  `w ≤ 34`, `x ≤ 27`, `y ≤ 23`, `z ≤ 21` (since each term is `≤ n`).
  A direct search (independent Python implementation of the exact Lean definition)
  confirms: below `50000` there are exactly `122` such numbers and the last three are
  `29137, 34974, 41405`.
* `H2` is the infinite tail: every `n > 41405` is representable.  This is the genuinely
  open content of the entry.

`main` shows that these two halves imply the full statement: the tail hypothesis makes
the set of non-represented numbers bounded by `41405`, so its cardinality is the one
computed in `H1`.
-/

namespace OMA.R_oeis_a267826_R1

open OMA.S_oeis_a267826

/-- Finite computational part: exactly `122` non-represented numbers below `41405 + 1`,
and `41405` is not representable. -/
def H1 : Prop := {n : ℕ | n ≤ 41405 ∧ ¬ Rep n}.ncard = 122 ∧ ¬ Rep 41405

/-- Infinite tail (the open core of the entry): every `n > 41405` is representable. -/
def H2 : Prop := ∀ n : ℕ, 41405 < n → Rep n

/-- Auxiliary: a non-represented `n` is necessarily `≤ 41405` once `H2` holds. -/
theorem not_rep_le_of_tail (htail : H2) {n : ℕ} (hn : ¬ Rep n) : n ≤ 41405 := by
  by_contra h
  exact hn (htail n (Nat.lt_of_not_le h))

/-- Auxiliary: under `H2` the set of non-represented numbers is the bounded one. -/
theorem not_rep_set_eq (htail : H2) :
    {n : ℕ | ¬ Rep n} = {n : ℕ | n ≤ 41405 ∧ ¬ Rep n} := by
  ext n
  constructor
  · intro hn
    exact ⟨not_rep_le_of_tail htail hn, hn⟩
  · intro hn
    exact hn.2

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a267826.main := by
  rintro ⟨hcount, h41405⟩ htail
  refine ⟨?_, h41405, htail⟩
  rw [not_rep_set_eq htail]
  exact hcount

end OMA.R_oeis_a267826_R1
