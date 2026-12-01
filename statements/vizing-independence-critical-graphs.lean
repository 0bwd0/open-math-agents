import Mathlib

/-!
# Vizing's independence number conjecture for edge-chromatic critical graphs

Source: V. G. Vizing, *Some unsolved problems in graph theory*, Uspekhi Mat. Nauk 23 (1968),
117–134 (Russian Math. Surveys 23 (1968), 125–141): if `G` is a `Δ`-critical graph on `n`
vertices, then its independence number is at most `n/2`. Known: when `n ≤ 2Δ` (Luo and Zhao,
2006), for overfull graphs, and approximately: `α(G) < 3n/5` (Woodall); E. Steffen,
*Approximating Vizing's independence number conjecture* (arXiv:1609.00808) reduces it to a
restricted class of critical graphs. Still open: the conjecture is described as unresolved in
Y. Cao, G. Chen, G. Jing, S. Shan, *Independence number of edge-chromatic critical graphs*
(arXiv:1805.05996), in arXiv:2301.02140 (2023), and as "still open" in a 2025 paper in
Operations Research Transactions (doi:10.15960/j.cnki.issn.1007-6093.2025.01.019).

A graph `G` with maximum degree `Δ` is `Δ`-critical (edge-chromatic critical of class 2) if it is
connected, its chromatic index is `Δ + 1`, and deleting any edge lowers the chromatic index, i.e.
`G − e` is `Δ`-edge-colourable for every edge `e`.

Modelling choices:
* `G` is a simple graph on `Fin n` with `Δ = G.maxDegree`. A proper `k`-edge-colouring is a map
  from the edge set to `Fin k` giving distinct colours to distinct edges sharing a vertex.
* "Chromatic index `Δ + 1`" is "not `Δ`-edge-colourable" (by Vizing's theorem it is then exactly
  `Δ + 1`); criticality is "`G.deleteEdges {e}` is `Δ`-edge-colourable for every edge `e`".
* `α(G) ≤ n/2` is: every independent set `s` satisfies `2|s| ≤ n`.
-/

namespace OMA.S_vizing_independence_critical_graphs

/-- `H` has a proper edge colouring with `k` colours. -/
def EdgeColorable {V : Type} (H : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ c : H.edgeSet → Fin k, ∀ e f : H.edgeSet, e ≠ f →
    (∃ v : V, v ∈ (e : Sym2 V) ∧ v ∈ (f : Sym2 V)) → c e ≠ c f

/-- Vizing: a `Δ`-critical graph on `n` vertices has independence number at most `n/2`. -/
theorem main : ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    G.Connected → ¬ EdgeColorable G G.maxDegree →
    (∀ e ∈ G.edgeSet, EdgeColorable (G.deleteEdges {e}) G.maxDegree) →
    ∀ s : Finset (Fin n), (∀ u ∈ s, ∀ v ∈ s, ¬ G.Adj u v) → 2 * s.card ≤ n := by
  sorry

end OMA.S_vizing_independence_critical_graphs
