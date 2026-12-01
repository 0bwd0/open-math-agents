import OMAReductions.R_oeis_a004000_R2

/-!
# Reduction oeis-a004000.R2.H2.R3: RATS narrows the open range

Reduction `oeis-a004000.R2` splits the target into `H1` (the conclusion for
`1 <= m <= 1000`, proved in `proofs/oeis-a004000.R2.H1.lean`) and `H2` (the conclusion for
`m > 1000`, the open core).

This reduction cuts a further finite piece off that open core:

* `H1` : the target conclusion for `1000 < m <= 5000` (finite, computable).
* `H2` : the target conclusion for `m > 5000`.

`main` is the case split on `m <= 5000`, so the two hypotheses are the two halves of
`oeis-a004000.R2.H2`. `H2` still carries the whole difficulty: an unbounded orbit avoiding
the orbit of `1` would refute it. `H1` is closed by the same orbit-graph certificate as
`R2.H1`: every value reached from `1001, ..., 5000` meets the orbit of `1` or one of the
four RATS cycles, and each edge is one kernel computation in insertion-sorted form.
-/

namespace OMA.R_oeis_a004000_R2_H2_R3

/-- The target conclusion for `1000 < m <= 5000`. -/
def H1 : Prop :=
  ∀ m : ℕ, 1000 < m → m ≤ 5000 →
    (∃ i j : ℕ, (OMA.S_oeis_a004000.rats)^[i] m = (OMA.S_oeis_a004000.rats)^[j] 1) ∨
      (∃ i p : ℕ, 0 < p ∧ (OMA.S_oeis_a004000.rats)^[i + p] m = (OMA.S_oeis_a004000.rats)^[i] m)

/-- The target conclusion for `m > 5000`: the open core, narrowed. -/
def H2 : Prop :=
  ∀ m : ℕ, 5000 < m →
    (∃ i j : ℕ, (OMA.S_oeis_a004000.rats)^[i] m = (OMA.S_oeis_a004000.rats)^[j] 1) ∨
      (∃ i p : ℕ, 0 < p ∧ (OMA.S_oeis_a004000.rats)^[i + p] m = (OMA.S_oeis_a004000.rats)^[i] m)

theorem main : H1 → H2 → OMA.R_oeis_a004000_R2.H2 := by
  intro h1 h2 m hm
  by_cases h : m ≤ 5000
  · exact h1 m hm h
  · exact h2 m (by omega)

end OMA.R_oeis_a004000_R2_H2_R3
