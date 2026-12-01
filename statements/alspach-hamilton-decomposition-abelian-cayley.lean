import Mathlib

/-!
# Alspach's conjecture on Hamilton decompositions of Cayley graphs of abelian groups

Source: B. Alspach, *Research problem 59*, Discrete Math. 50 (1984), 115: every connected
`2k`-valent Cayley graph of a finite abelian group has a Hamilton decomposition, i.e. its edge
set is the disjoint union of `k` Hamiltonian cycles. Known for `k = 1` (trivial) and `k = 2`
(J.-C. Bermond, O. Favaron, M. Maheo, J. Combin. Theory Ser. B 46 (1989)), and for further
families (e.g. groups of odd order with restrictions, some 6-valent cases). Still open: described
as a long-standing open conjecture about which little is known in J. Erde, F. Lehner, M. Pitz,
*Hamilton decompositions of one-ended Cayley graphs*, J. Combin. Theory Ser. B (2020)
(arXiv:1709.09463), and in J. Erde, F. Lehner, *Hamiltonian decompositions of 4-regular Cayley
graphs of infinite abelian groups*, J. Graph Theory (2022) (arXiv:2006.09759); no later
resolution is known (searches up to November 2026). This is a different statement from the
formal-conjectures entry `AlspachConjecture` (Alspach's conjecture on decompositions of complete
graphs into cycles of prescribed lengths, proved by Bryant, Horsley and Pettersson in 2014).

Statement: let `A` be a finite abelian group and `S ⊆ A` a symmetric generating set not
containing `0`, with `|S| = 2k` even. Then the Cayley graph `Cay(A, S)` (with `x ∼ y` iff
`y − x ∈ S`) decomposes into `k` edge-disjoint Hamiltonian cycles.

Modelling choices:
* `A` is a finite additive commutative group; `S` is a `Finset` with `0 ∉ S`, `-S = S`, and
  `AddSubgroup.closure S = ⊤` (the Cayley graph is connected). Its valency is `|S|`, which is
  required to be even and positive. Involutions in `S` are allowed: each contributes one edge at
  every vertex, as in the usual definition.
* The Cayley graph is `SimpleGraph.fromRel (fun x y => y - x ∈ S)`; since `S` is symmetric and
  `0 ∉ S`, `x ∼ y ↔ y - x ∈ S`.
* A Hamilton decomposition is a family of `|S|/2` closed walks, each a Hamiltonian cycle
  (`Walk.IsHamiltonianCycle`), such that every edge lies on exactly one of them.
-/

namespace OMA.S_alspach_hamilton_decomposition_abelian_cayley

/-- The Cayley graph of `A` with connection set `S`. -/
def cayleyGraph {A : Type} [AddCommGroup A] (S : Finset A) : SimpleGraph A :=
  SimpleGraph.fromRel fun x y => y - x ∈ S

/-- Alspach: a connected `2k`-valent Cayley graph of a finite abelian group is the edge-disjoint
union of `k` Hamiltonian cycles. -/
theorem main : ∀ (A : Type) [AddCommGroup A] [Fintype A] [DecidableEq A] (S : Finset A),
    (0 : A) ∉ S → (∀ s ∈ S, -s ∈ S) → AddSubgroup.closure (S : Set A) = ⊤ →
    Even S.card → 0 < S.card →
    ∃ (v : Fin (S.card / 2) → A) (c : ∀ i, (cayleyGraph S).Walk (v i) (v i)),
      (∀ i, (c i).IsHamiltonianCycle) ∧
      ∀ e ∈ (cayleyGraph S).edgeSet, ∃! i, e ∈ (c i).edges := by
  sorry

end OMA.S_alspach_hamilton_decomposition_abelian_cayley
