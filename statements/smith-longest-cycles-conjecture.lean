import Mathlib

/-!
# Smith's conjecture on intersections of longest cycles

Source: conjecture of S. Smith, recorded in M. Grötschel, *On intersections of longest cycles*,
in Graph Theory and Combinatorics (B. Bollobás, ed.), Academic Press (1984), 171–189: for every
`k ≥ 2`, any two longest cycles of a `k`-connected graph have at least `k` vertices in common.
The bound is sharp (`K_{k, n-k}` with `n ≥ 3k`). Known for `2 ≤ k ≤ 8` and when
`n ≤ 9k - 30` (arXiv:2611.07145) or `k ≥ (n + 16)/7` (Discrete Math. 2024); the best general
bounds are `Ω(k^{8/11})` (D. Chen, arXiv:2608.30353) and `k/600` (arXiv:2609.20724, 2026), which
describes the conjecture as still open.

Modelling choices:
* `G` is a simple graph on a finite type `V`. It is `k`-connected if it has more than `k`
  vertices and deleting any set of fewer than `k` vertices leaves a connected graph (the induced
  graph on the complement).
* A cycle is a closed walk `c` with `c.IsCycle`; it is a longest cycle if no cycle of `G` has
  greater length. The vertex set of a cycle is `c.support.toFinset`.
-/

namespace OMA.S_smith_longest_cycles_conjecture

/-- `G` is `k`-connected: more than `k` vertices, and removing fewer than `k` vertices leaves a
connected graph. -/
def IsKConnected {V : Type} [Fintype V] (G : SimpleGraph V) (k : ℕ) : Prop :=
  k < Fintype.card V ∧ ∀ S : Finset V, S.card < k → (G.induce ((↑S : Set V)ᶜ)).Connected

/-- `c` is a longest cycle of `G`. -/
def IsLongestCycle {V : Type} {G : SimpleGraph V} {u : V} (c : G.Walk u u) : Prop :=
  c.IsCycle ∧ ∀ (v : V) (d : G.Walk v v), d.IsCycle → d.length ≤ c.length

/-- Smith: in a `k`-connected graph (`k ≥ 2`) any two longest cycles share at least `k`
vertices. -/
theorem main : ∀ (k : ℕ), 2 ≤ k → ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V),
    IsKConnected G k → ∀ (u v : V) (c : G.Walk u u) (d : G.Walk v v),
      IsLongestCycle c → IsLongestCycle d → k ≤ (c.support.toFinset ∩ d.support.toFinset).card := by
  sorry

end OMA.S_smith_longest_cycles_conjecture
