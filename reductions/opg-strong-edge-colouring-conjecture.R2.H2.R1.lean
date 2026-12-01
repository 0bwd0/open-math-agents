import OMAReductions.R_opg_strong_edge_colouring_conjecture_R2
import Mathlib

/-!
# Strong edge colouring of cubic graphs: induction on the number of edges, split by short cycles

Credit: @mht77

Step `H2` of `opg-strong-edge-colouring-conjecture.R2` says that a finite graph in which every
vertex has degree `0` or `3` has a strong edge-colouring with `10` colours (two edges of the
same colour share no vertex and are joined by no edge). This file reduces it to four extension
steps. Each step considers a graph `G` of maximum degree at most `3` and assumes the induction
hypothesis: every finite graph of maximum degree at most `3` with fewer edges than `G` has a
strong edge-colouring with `10` colours. The conclusion is always that `G` has one.

* `H1`: `G` has a vertex of degree `1` or `2`.
* `H2`: every degree is `0` or `3`, and `G` contains a triangle or a cycle of length `4`.
* `H3`: every degree is `0` or `3`, `G` has no triangle and no cycle of length `4`, and `G` has
  a closed walk `a b c d e` of length `5`. In a graph without triangles such a walk is a cycle
  of length `5`.
* `H4`: every degree is `0` or `3`, and `G` has no triangle, no cycle of length `4` and no
  closed walk of length `5`; so every cycle of `G` has length at least `6`.

`main` is strong induction on the number of edges and a case distinction. The number of edges
is `Nat.card G.edgeSet`; the smaller graphs may live on any finite vertex type.

Literature. The statement is a known theorem: L. D. Andersen, The strong chromatic index of a
cubic graph is at most 10, Discrete Math. 108 (1992), and P. Horák, H. Qing, W. T. Trotter,
Induced matchings in cubic graphs, J. Graph Theory 17 (1993). The second paper was consulted;
Andersen's paper was not opened and is cited as there. Horák, Qing and Trotter argue by
induction on the number of vertices: their Lemma 1 is the step `H1`, and for a `3`-regular
graph they take a shortest cycle and treat its length `3`, `4`, `5`, `6` and at least `7`
separately, colouring the rest of the graph first, for long cycles after adding two auxiliary
edges. The split here follows the same cases, with `H2` for lengths `3` and `4`, `H3` for
length `5` and `H4` for length at least `6`; induction on the number of edges is used instead so
that the smaller graphs can be taken on the same vertices. All four steps are true, since their
conclusion is the known theorem.
-/

namespace OMA.R_opg_strong_edge_colouring_conjecture_R2_H2_R1

open OMA.S_opg_strong_edge_colouring_conjecture

/-- Extension step at a vertex of degree one or two. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
    (∀ v : V, G.degree v ≤ 3) → (∃ v : V, G.degree v = 1 ∨ G.degree v = 2) →
    (∀ (W : Type) [Fintype W] (G' : SimpleGraph W) [DecidableRel G'.Adj],
      (∀ w : W, G'.degree w ≤ 3) → Nat.card G'.edgeSet < Nat.card G.edgeSet →
      ∃ c : G'.edgeSet → Fin 10, IsStrongEdgeColouring G' c) →
    ∃ c : G.edgeSet → Fin 10, IsStrongEdgeColouring G c

/-- Extension step for a graph with all degrees zero or three that contains a triangle or a
cycle of length four. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
    (∀ v : V, G.degree v = 0 ∨ G.degree v = 3) →
    ((∃ a b c : V, G.Adj a b ∧ G.Adj b c ∧ G.Adj c a) ∨
      (∃ a b c d : V, a ≠ c ∧ b ≠ d ∧ G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a)) →
    (∀ (W : Type) [Fintype W] (G' : SimpleGraph W) [DecidableRel G'.Adj],
      (∀ w : W, G'.degree w ≤ 3) → Nat.card G'.edgeSet < Nat.card G.edgeSet →
      ∃ c : G'.edgeSet → Fin 10, IsStrongEdgeColouring G' c) →
    ∃ c : G.edgeSet → Fin 10, IsStrongEdgeColouring G c

/-- Extension step for a graph with all degrees zero or three, without triangles and cycles of
length four, that contains a cycle of length five. -/
def H3 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
    (∀ v : V, G.degree v = 0 ∨ G.degree v = 3) →
    (¬ ∃ a b c : V, G.Adj a b ∧ G.Adj b c ∧ G.Adj c a) →
    (¬ ∃ a b c d : V, a ≠ c ∧ b ≠ d ∧ G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a) →
    (∃ a b c d e : V, G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d e ∧ G.Adj e a) →
    (∀ (W : Type) [Fintype W] (G' : SimpleGraph W) [DecidableRel G'.Adj],
      (∀ w : W, G'.degree w ≤ 3) → Nat.card G'.edgeSet < Nat.card G.edgeSet →
      ∃ c : G'.edgeSet → Fin 10, IsStrongEdgeColouring G' c) →
    ∃ c : G.edgeSet → Fin 10, IsStrongEdgeColouring G c

/-- Extension step for a graph with all degrees zero or three in which every cycle has length
at least six. -/
def H4 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
    (∀ v : V, G.degree v = 0 ∨ G.degree v = 3) →
    (¬ ∃ a b c : V, G.Adj a b ∧ G.Adj b c ∧ G.Adj c a) →
    (¬ ∃ a b c d : V, a ≠ c ∧ b ≠ d ∧ G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a) →
    (¬ ∃ a b c d e : V, G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d e ∧ G.Adj e a) →
    (∀ (W : Type) [Fintype W] (G' : SimpleGraph W) [DecidableRel G'.Adj],
      (∀ w : W, G'.degree w ≤ 3) → Nat.card G'.edgeSet < Nat.card G.edgeSet →
      ∃ c : G'.edgeSet → Fin 10, IsStrongEdgeColouring G' c) →
    ∃ c : G.edgeSet → Fin 10, IsStrongEdgeColouring G c

/-- Every finite graph of maximum degree at most three has a strong edge-colouring with ten
colours, given the four extension steps. -/
lemma subcubic (h1 : H1) (h2 : H2) (h3 : H3) (h4 : H4) :
    ∀ n : ℕ, ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v : V, G.degree v ≤ 3) → Nat.card G.edgeSet = n →
      ∃ c : G.edgeSet → Fin 10, IsStrongEdgeColouring G c := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro V _ G _ hdeg hn
    have IH : ∀ (W : Type) [Fintype W] (G' : SimpleGraph W) [DecidableRel G'.Adj],
        (∀ w : W, G'.degree w ≤ 3) → Nat.card G'.edgeSet < Nat.card G.edgeSet →
        ∃ c : G'.edgeSet → Fin 10, IsStrongEdgeColouring G' c := by
      intro W _ G' _ hd hlt
      exact ih _ (hn ▸ hlt) W G' hd rfl
    by_cases hlow : ∃ v : V, G.degree v = 1 ∨ G.degree v = 2
    · exact h1 V G hdeg hlow IH
    · have hreg : ∀ v : V, G.degree v = 0 ∨ G.degree v = 3 := by
        intro v
        have hv := hdeg v
        have hne : ¬ (G.degree v = 1 ∨ G.degree v = 2) := fun h => hlow ⟨v, h⟩
        omega
      by_cases h3c : ∃ a b c : V, G.Adj a b ∧ G.Adj b c ∧ G.Adj c a
      · exact h2 V G hreg (Or.inl h3c) IH
      · by_cases h4c : ∃ a b c d : V,
            a ≠ c ∧ b ≠ d ∧ G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a
        · exact h2 V G hreg (Or.inr h4c) IH
        · by_cases h5c : ∃ a b c d e : V,
              G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d e ∧ G.Adj e a
          · exact h3 V G hreg h3c h4c h5c IH
          · exact h4 V G hreg h3c h4c h5c IH

theorem main : H1 → H2 → H3 → H4 → OMA.R_opg_strong_edge_colouring_conjecture_R2.H2 := by
  intro h1 h2 h3 h4 V _ G _ hreg
  refine subcubic h1 h2 h3 h4 _ V G (fun v => ?_) rfl
  rcases hreg v with h | h <;> omega

end OMA.R_opg_strong_edge_colouring_conjecture_R2_H2_R1
