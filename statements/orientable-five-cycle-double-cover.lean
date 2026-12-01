import Mathlib

/-!
# Orientable 5-cycle double cover conjecture (Archdeacon, Jaeger)

Source: D. Archdeacon, *Face colorings of embedded graphs*, J. Graph Theory 8 (1984), 387–398,
and F. Jaeger, *Nowhere-zero flow problems*, in Selected Topics in Graph Theory 3, Academic
Press (1988), 71–95: every bridgeless graph has an orientable 5-cycle double cover. It is one of
the strongest forms of the cycle double cover conjecture. Still open: listed as Conjecture 21
(Archdeacon and Jaeger) among the open strengthenings in *A proof of the cycle double cover
conjecture by OpenAI: an exposition* (arXiv:2607.16356, July 2026), whose proof concerns the
unoriented conjecture; verified by computer for all snarks on at most 36 vertices
(G. Brinkmann, J. Goedgebeur, J. Hägglund, K. Markström, *Generation and properties of snarks*,
arXiv:1206.6690). Related entry on the site: `opg-m-n-cycle-covers` (the unoriented 5-cycle
double cover conjecture of Celmins and Preissmann), which this statement implies.

In the cycle double cover literature a "cycle" is an even subgraph (every degree even). A
`k`-cycle double cover is a family of `k` even subgraphs such that every edge lies in exactly two
of them; it is orientable if each of them can be oriented so that every vertex has equal in- and
out-degree and the two subgraphs containing an edge traverse it in opposite directions.

Modelling choices:
* `G` is a simple graph on a finite type `V`; bridgeless means every edge lies on a cycle.
* An oriented even subgraph is a set `D i` of darts (oriented edges) containing at most one of
  the two orientations of each edge, with in-degree equal to out-degree at every vertex. The
  family covers every edge twice in opposite directions exactly when every dart lies in exactly
  one `D i`. The underlying edge sets of the `D i` are then the five even subgraphs.
-/

namespace OMA.S_orientable_five_cycle_double_cover

/-- `G` has an orientable 5-cycle double cover, given by five sets of darts. -/
def HasOrientable5CDC {V : Type} (G : SimpleGraph V) : Prop :=
  ∃ D : Fin 5 → Set G.Dart,
    (∀ d : G.Dart, ∃! i, d ∈ D i) ∧
    (∀ i, ∀ d ∈ D i, d.symm ∉ D i) ∧
    (∀ i v, {d | d ∈ D i ∧ d.fst = v}.ncard = {d | d ∈ D i ∧ d.snd = v}.ncard)

/-- Archdeacon–Jaeger: every bridgeless finite graph has an orientable 5-cycle double cover. -/
theorem main : ∀ (V : Type) [Finite V] (G : SimpleGraph V),
    (∀ e ∈ G.edgeSet, ∃ (u : V) (c : G.Walk u u), c.IsCycle ∧ e ∈ c.edges) →
    HasOrientable5CDC G := by
  sorry

end OMA.S_orientable_five_cycle_double_cover
