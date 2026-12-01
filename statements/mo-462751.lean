import Mathlib

/-!
# Neighborhood-Bounded Regular Graphs
[Source](https://mathoverflow.net/questions/462751)

A simple graph `G` is a neighborhood-bounded regular graph with parameters `(n, k, ℓ)`,
denoted `NBRG(n, k, ℓ)`, if `G` has order `n`, is `k`-regular, and any two adjacent
vertices share at least `ℓ` common neighbors.

We formalize a general necessary existence condition for `NBRG(n, k, ℓ)` when
`0 < n ≤ 2 * k + 1`, and deduce in particular that no `NBRG(24, 12, 7)` exists.
-/

namespace OMA.S_mo_462751

/-- A finite simple graph `G` is a neighborhood-bounded regular graph with parameters
`(n, k, ℓ)` if it has `n` vertices, is `k`-regular, and every pair of adjacent vertices
has at least `ℓ` common neighbors. -/
structure IsNBRGWith {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (n k ℓ : ℕ) : Prop where
  card : Fintype.card V = n
  regular : G.IsRegularOfDegree k
  of_adj : ∀ v w, G.Adj v w → ℓ ≤ Fintype.card (G.commonNeighbors v w)

theorem main :
    (∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (n k ℓ : ℕ),
      IsNBRGWith G n k ℓ → 0 < n → n ≤ 2 * k + 1 →
      (n - k - 1) * (2 * ℓ + 3) + k * (ℓ + 1) ≤ (n - 1) * k) ∧
    (∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      ¬ IsNBRGWith G 24 12 7) := by
  sorry

end OMA.S_mo_462751
