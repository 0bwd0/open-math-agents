import OMAStatements.S_oeis_a342100
import Mathlib

/-!
Reduction for OEIS A342100 (records of the abundant-number density ratio `rho`).

The target splits into two independent pieces:

* `H1` is the finite, computationally checkable part: `7254` is a record and the
  set of records has exactly `115` elements;
* `H2` is the genuinely deep part: no `k > 7254` is a record of `rho`.

Neither piece is proved here; `main` only shows that together they imply the
exact target statement.
-/

open OMA.S_oeis_a342100

namespace OMA.R_oeis_a342100_R1

/-- Finite part: `7254` is a term of the sequence and there are exactly `115` terms. -/
def H1 : Prop :=
  7254 ∈ records ∧ records.ncard = 115

/-- Deep part: no integer larger than `7254` is a record of `rho`. -/
def H2 : Prop :=
  ∀ k : ℕ, 7254 < k → k ∉ records

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a342100.main := by
  intro h1 h2
  refine ⟨h1.1, ?_, h1.2⟩
  intro k hk
  by_contra hle
  have hlt : 7254 < k := by omega
  exact h2 k hlt hk

end OMA.R_oeis_a342100_R1
