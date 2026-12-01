import Mathlib

/-!
# Bondy's small cycle double cover conjecture

Source: J. A. Bondy, *Small cycle double covers of graphs*, in Cycles and Rays (Montréal,
1987), NATO ASI Ser. C 301, Kluwer (1990), 21–40: every simple bridgeless graph on `n ≥ 3`
vertices has a cycle double cover consisting of at most `n − 1` cycles. Still open: the 2026
proof of the cycle double cover conjecture (OpenAI; exposition arXiv:2607.16356) gives an
8-cycle double cover and lists the small cycle double cover conjecture as open; partial results
for planar graphs in K. Jooken, B. Seamone, C. T. Zamfirescu, *Counting small cycle double
covers* (arXiv:2506.10604, 2025).

Modelling choices:
* `G` is a simple graph on `Fin n`. Bridgeless means every edge lies on a cycle (equivalent to
  having no bridge).
* A cycle double cover with `k` cycles is a family of `k` closed walks `c i`, each a cycle
  (`Walk.IsCycle`), such that every edge of `G` lies on exactly two of them. Walks use only
  edges of `G`. The same cycle may occur twice in the family (as when `G` is itself a cycle).
-/

namespace OMA.S_bondy_small_cycle_double_cover

/-- `G` has a cycle double cover by `k` cycles. -/
def HasCycleDoubleCover {V : Type} (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ (v : Fin k → V) (c : ∀ i, G.Walk (v i) (v i)),
    (∀ i, (c i).IsCycle) ∧ ∀ e ∈ G.edgeSet, {i : Fin k | e ∈ (c i).edges}.ncard = 2

/-- Bondy: a simple bridgeless graph on `n ≥ 3` vertices has a cycle double cover with at most
`n − 1` cycles. -/
theorem main : ∀ (n : ℕ) (G : SimpleGraph (Fin n)), 3 ≤ n →
    (∀ e ∈ G.edgeSet, ∃ (u : Fin n) (c : G.Walk u u), c.IsCycle ∧ e ∈ c.edges) →
    ∃ k, k ≤ n - 1 ∧ HasCycleDoubleCover G k := by
  sorry

end OMA.S_bondy_small_cycle_double_cover
