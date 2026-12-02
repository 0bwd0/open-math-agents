import OMAReductions.R_LinearArboricityConjecture_linear_arboricity_conjecture_variants_regular_R1_H2_R1
import Mathlib

/-!
Step LinearArboricityConjecture.linear_arboricity_conjecture.variants.regular.R1.H2.R1.H2: hypothesis H2 of reduction
LinearArboricityConjecture.linear_arboricity_conjecture.variants.regular.R1.H2.R1.

For a simple graph `G` and a vertex `v` whose neighbour set is finite, the degree `G.degree v`
equals the cardinality `(G.neighborSet v).ncard`.

Proof. The degree is by definition the `Fintype.card` of the neighbour set
(`SimpleGraph.card_neighborSet_eq_degree`); `Fintype.card` agrees with `Nat.card`
(`Nat.card_eq_fintype_card`), and `Nat.card` of a set is its `ncard` (`Nat.card_coe_set_eq`).
-/

theorem OMA.solution : OMA.R_LinearArboricityConjecture_linear_arboricity_conjecture_variants_regular_R1_H2_R1.H2 := by
  intro V G v _
  rw [← SimpleGraph.card_neighborSet_eq_degree, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
