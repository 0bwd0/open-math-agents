import Mathlib

/-!
# Hartsfield–Ringel antimagic graph conjecture

Source: N. Hartsfield and G. Ringel, *Pearls in Graph Theory*, Academic Press (1990), where
antimagic labellings are introduced and it is conjectured that every connected graph other than
`K₂` is antimagic. Partial results: graphs of minimum degree `Ω(log n)` and complete partite
graphs other than `K₂` (N. Alon, G. Kaplan, A. Lev, Y. Roditty, R. Yuster, *Dense graphs are
antimagic*, J. Graph Theory 47 (2004), arXiv:math/0304198), regular graphs (odd degree:
arXiv:1303.4850; even degree later), graphs with a vertex of degree at least `n - 3`, trees
without vertices of degree 2. Still open in general: F. Beaudoire, C. Bentz, C. Picouleau
(arXiv:2603.02956, March 2026) state that the conjecture is open.

A graph with `m` edges is antimagic if its edges can be labelled bijectively by `1, …, m` so
that the vertex sums (the sum of the labels of the edges at a vertex) are pairwise distinct.
Conjecture: every connected graph other than `K₂` is antimagic.

Modelling choices:
* `G` is a simple graph on `Fin n`. A connected graph on 2 vertices is exactly `K₂`, so "other
  than `K₂`" is `n ≠ 2` (the graph on one vertex is trivially antimagic; `n = 0` is excluded
  by connectedness).
* The labelling is a function `f : Sym2 (Fin n) → ℕ` that maps the edge set bijectively onto
  `{1, …, m}` (`Set.BijOn`), where `m = |E(G)|`; values off the edge set are irrelevant.
* The vertex sum at `v` is `∑_{w ∼ v} f(vw)`.
-/

namespace OMA.S_hartsfield_ringel_antimagic_conjecture

/-- Hartsfield–Ringel: every connected graph other than `K₂` has an antimagic labelling. -/
theorem main : ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj], G.Connected → n ≠ 2 →
    ∃ f : Sym2 (Fin n) → ℕ, Set.BijOn f G.edgeSet (Set.Icc 1 G.edgeFinset.card) ∧
      Function.Injective fun v => ∑ w ∈ G.neighborFinset v, f s(v, w) := by
  sorry

end OMA.S_hartsfield_ringel_antimagic_conjecture
