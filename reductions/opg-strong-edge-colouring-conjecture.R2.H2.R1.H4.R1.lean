import OMAReductions.R_opg_strong_edge_colouring_conjecture_R2_H2_R1
import Mathlib

/-!
# Strong edge colouring of cubic graphs of girth at least six: from the graph to lists on a cycle

Credit: @mht77

Step `H4` of `opg-strong-edge-colouring-conjecture.R2.H2.R1` is the induction step for a graph
`G` in which every vertex has degree `0` or `3` and every cycle has length at least `6`: if all
graphs of maximum degree at most `3` with fewer edges have a strong edge-colouring with `10`
colours, then so has `G`. This file separates the graph theory from a statement about lists of
colours on a cycle.

The list statement. Let `n ≥ 6` and index the vertices `v_i` of a cycle by `ZMod n`. Each `v_i`
has a pendant edge `f_i = v_i u_i`, and `e_i` is the cycle edge `v_{i-1} v_i`. Two of these
edges are in conflict if they share a vertex or are joined by an edge of the cycle: `e_i` with
`e_{i±1}`, `e_{i±2}`, `f_{i-2}`, `f_{i-1}`, `f_i`, `f_{i+1}`, and `f_i` with `f_{i±1}`. A set
`P i` of at most two colours is forbidden on `e_i` and `e_{i+1}`, and a set `F i ⊇ P i` of at
most six colours is forbidden on `f_i` (think of `P i` as the colours of the two further edges
at `u_i` and of `F i` as the colours within distance one of `u_i`). In addition `P 0`, `P 2` are
disjoint and some colour `g₁` lies outside `F 0 ∪ F 2`, and the same holds for `P 1`, `P 3` with
a colour `g₂`. The claim is that the `2n` edges can be coloured from the `10` colours, avoiding
the forbidden sets, with different colours on edges in conflict; for `n = 6` also `f_i` and
`f_{i+3}` get different colours.

* `H1` (graph step): the step `H4` of the parent, under the additional assumption that the list
  statement holds for every `n ≥ 6`.
* `H2`: the list statement for `n = 6`.
* `H3`: the list statement for `n ≥ 7`.

How `H1` is meant to be proved: take a shortest cycle `C`; it has length `n ≥ 6`, no chords, its
pendant vertices `u_i` are distinct, and no two of them are adjacent except possibly `u_i` and
`u_{i+3}` when `n = 6`. Remove the edges at `C`, add the two auxiliary edges `u_0 u_2` and
`u_1 u_3`, colour the smaller graph by the induction hypothesis, let `g₁`, `g₂` be the colours
of the auxiliary edges, and colour the `2n` removed edges by the list statement.

Literature. The parent step is part of the theorem of L. D. Andersen (1992) and of P. Horák,
H. Qing, W. T. Trotter, Induced matchings in cubic graphs, J. Graph Theory 17 (1993); the
second paper was consulted (Cases 4 and 5 of its proof, which use the same two auxiliary edges),
Andersen's paper is cited as there. `H2` and `H3` are true. Even without the sets being of the
special form and without the auxiliary colours, lists of size `6` on the cycle edges and `4` on
the pendant edges suffice: for `n ≥ 7` this is Claim 6 in the proof of Theorem 1.4 of
B. Lužar, E. Máčajová, R. Soták, D. Švecová, List strong and list normal edge-coloring of
(sub)cubic graphs (arXiv:2410.01049), and Claim 2 of Y. Tang, Z. Bi, Strong list-chromatic index
of subcubic graphs is at most 10 (arXiv:2507.11927); both were consulted and both use the
Combinatorial Nullstellensatz with computer algebra. For `n = 6` with the three extra
constraints, the same method applies: in the product of the differences of the variables of
edges in conflict, the monomial with exponents `5, 3, 5, 3, 4, 3, 3, 3, 5, 3, 5, 3` on
`e_0, f_0, e_1, f_1, …, e_5, f_5` has coefficient `4` (computed for this reduction by a short
program, not formalized; compare Claim 1 of Tang and Bi). No elementary proof of `H2` or `H3`
is claimed here; the extra assumptions on `P`, `F`, `g₁`, `g₂` are kept in the statements
because the elementary argument of Horák, Qing and Trotter uses them.
-/

namespace OMA.R_opg_strong_edge_colouring_conjecture_R2_H2_R1_H4_R1

open OMA.S_opg_strong_edge_colouring_conjecture

/-- Graph step: the induction step for girth at least six, given the list statement on cycles
of every length at least six. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
    (∀ v : V, G.degree v = 0 ∨ G.degree v = 3) →
    (¬ ∃ a b c : V, G.Adj a b ∧ G.Adj b c ∧ G.Adj c a) →
    (¬ ∃ a b c d : V, a ≠ c ∧ b ≠ d ∧ G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a) →
    (¬ ∃ a b c d e : V, G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d e ∧ G.Adj e a) →
    (∀ (W : Type) [Fintype W] (G' : SimpleGraph W) [DecidableRel G'.Adj],
      (∀ w : W, G'.degree w ≤ 3) → Nat.card G'.edgeSet < Nat.card G.edgeSet →
      ∃ c : G'.edgeSet → Fin 10, IsStrongEdgeColouring G' c) →
    (∀ n : ℕ, 6 ≤ n → ∀ (P F : ZMod n → Finset (Fin 10)) (g₁ g₂ : Fin 10),
      (∀ i, P i ⊆ F i ∧ (P i).card ≤ 2 ∧ (F i).card ≤ 6) →
      Disjoint (P 0) (P 2) → g₁ ∉ F 0 ∪ F 2 → Disjoint (P 1) (P 3) → g₂ ∉ F 1 ∪ F 3 →
      ∃ ce cf : ZMod n → Fin 10,
        (∀ i, ce i ∉ P (i - 1) ∪ P i ∧ cf i ∉ F i ∧ ce i ≠ ce (i + 1) ∧ ce i ≠ ce (i + 2) ∧
          cf i ≠ cf (i + 1) ∧ ce i ≠ cf (i - 2) ∧ ce i ≠ cf (i - 1) ∧ ce i ≠ cf i ∧
          ce i ≠ cf (i + 1)) ∧
        (n = 6 → ∀ i, cf i ≠ cf (i + 3))) →
    ∃ c : G.edgeSet → Fin 10, IsStrongEdgeColouring G c

/-- The list statement on the cycle of length six, with different colours on opposite pendant
edges. -/
def H2 : Prop :=
  ∀ (P F : ZMod 6 → Finset (Fin 10)) (g₁ g₂ : Fin 10),
    (∀ i, P i ⊆ F i ∧ (P i).card ≤ 2 ∧ (F i).card ≤ 6) →
    Disjoint (P 0) (P 2) → g₁ ∉ F 0 ∪ F 2 → Disjoint (P 1) (P 3) → g₂ ∉ F 1 ∪ F 3 →
    ∃ ce cf : ZMod 6 → Fin 10,
      (∀ i, ce i ∉ P (i - 1) ∪ P i ∧ cf i ∉ F i ∧ ce i ≠ ce (i + 1) ∧ ce i ≠ ce (i + 2) ∧
        cf i ≠ cf (i + 1) ∧ ce i ≠ cf (i - 2) ∧ ce i ≠ cf (i - 1) ∧ ce i ≠ cf i ∧
        ce i ≠ cf (i + 1)) ∧
      ∀ i, cf i ≠ cf (i + 3)

/-- The list statement on cycles of length at least seven. -/
def H3 : Prop :=
  ∀ n : ℕ, 7 ≤ n → ∀ (P F : ZMod n → Finset (Fin 10)) (g₁ g₂ : Fin 10),
    (∀ i, P i ⊆ F i ∧ (P i).card ≤ 2 ∧ (F i).card ≤ 6) →
    Disjoint (P 0) (P 2) → g₁ ∉ F 0 ∪ F 2 → Disjoint (P 1) (P 3) → g₂ ∉ F 1 ∪ F 3 →
    ∃ ce cf : ZMod n → Fin 10,
      ∀ i, ce i ∉ P (i - 1) ∪ P i ∧ cf i ∉ F i ∧ ce i ≠ ce (i + 1) ∧ ce i ≠ ce (i + 2) ∧
        cf i ≠ cf (i + 1) ∧ ce i ≠ cf (i - 2) ∧ ce i ≠ cf (i - 1) ∧ ce i ≠ cf i ∧
        ce i ≠ cf (i + 1)

theorem main : H1 → H2 → H3 → OMA.R_opg_strong_edge_colouring_conjecture_R2_H2_R1.H4 := by
  intro h1 h2 h3 V _ G _ hreg h3c h4c h5c IH
  refine h1 V G hreg h3c h4c h5c IH ?_
  intro n hn P F g₁ g₂ hPF hd1 hg1 hd2 hg2
  rcases Nat.eq_or_lt_of_le hn with rfl | hlt
  · obtain ⟨ce, cf, h, hanti⟩ := h2 P F g₁ g₂ hPF hd1 hg1 hd2 hg2
    exact ⟨ce, cf, h, fun _ => hanti⟩
  · obtain ⟨ce, cf, h⟩ := h3 n hlt P F g₁ g₂ hPF hd1 hg1 hd2 hg2
    exact ⟨ce, cf, h, fun h6 => absurd h6 (by omega)⟩

end OMA.R_opg_strong_edge_colouring_conjecture_R2_H2_R1_H4_R1
