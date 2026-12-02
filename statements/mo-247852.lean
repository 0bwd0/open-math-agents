import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Card
import Mathlib.Order.BooleanAlgebra.Defs

/-!
# Exact bottleneck hypergraph contraction by subset dynamic programming

Source: https://mathoverflow.net/questions/247852

Hyperedges have nonempty support and retain their individual identities,
so parallel hyperedges count separately. Before contracting, each
original vertex can remove its singleton edges at a charge equal to its
degree. Including that preprocessing does not change the optimum:
the first operation involving a vertex already pays its original degree
if it has not removed its singleton edges.

For a completed block S, its boundary is the hyperedges meeting S with
at least one vertex outside S. Immediately before a merge the surviving
edges charged by the source rule are the union of the selected blocks'
boundaries. Each such merge can be refined to binary merges without
increasing the peak charge.

This yields a subset recurrence for the optimal width: try every
nonempty proper A ⊂ S, take the maximum of the widths for A and S \ A
and the size of their boundary union, then minimize over A. Singleton
widths are degrees. The formal test implements the equivalent threshold
recurrence and searches budgets up to the number of hyperedges.
Tabulating the minimizing recurrence, or memoizing the test at a
fixed budget, uses O(3^n) split examinations with polynomial work each.

Subset search also appears in tensor network contraction optimization,
for example in Pfeifer, Haegeman and Verstraete
(https://doi.org/10.1103/PhysRevE.90.033315).
-/

namespace OMA.S_mo_247852

open Finset

structure Hypergraph (V E : Type*) where
  support : E → Finset V
  support_nonempty : ∀ e, (support e).Nonempty

def degree {V E : Type*} [DecidableEq V] [Fintype E]
    (G : Hypergraph V E) (v : V) : ℕ :=
  (univ.filter fun e => v ∈ G.support e).card

def boundary {V E : Type*} [DecidableEq V] [Fintype E]
    (G : Hypergraph V E) (S : Finset V) : Finset E :=
  univ.filter fun e => (G.support e ∩ S).Nonempty ∧ ¬G.support e ⊆ S

def disjointBlocks {V : Type*} [DecidableEq V] (C : Finset (Finset V)) : Prop :=
  ∀ A ∈ C, ∀ B ∈ C, A ≠ B → Disjoint A B

def charged {V E : Type*} [DecidableEq V] [Fintype E]
    (G : Hypergraph V E) (parts selected : Finset (Finset V)) : Finset E :=
  univ.filter fun e => (∃ A ∈ selected, (G.support e ∩ A).Nonempty) ∧
    ∀ B ∈ parts, ¬G.support e ⊆ B

inductive BatchFeasible {V E : Type*} [DecidableEq V] [DecidableEq E] [Fintype E]
    (G : Hypergraph V E) (W : ℕ) : Finset V → Prop
  | leaf (v : V) (h : degree G v ≤ W) : BatchFeasible G W {v}
  | merge (children : Finset (Finset V))
      (hn : children.Nonempty) (hd : disjointBlocks children)
      (sub : ∀ S ∈ children, BatchFeasible G W S)
      (h : (children.biUnion (boundary G)).card ≤ W) :
      BatchFeasible G W (children.biUnion id)

inductive BinaryFeasible {V E : Type*} [DecidableEq V] [DecidableEq E] [Fintype E]
    (G : Hypergraph V E) (W : ℕ) : Finset V → Prop
  | leaf (v : V) (h : degree G v ≤ W) : BinaryFeasible G W {v}
  | merge (A B : Finset V) (hd : Disjoint A B)
      (left : BinaryFeasible G W A) (right : BinaryFeasible G W B)
      (h : (boundary G A ∪ boundary G B).card ≤ W) :
      BinaryFeasible G W (A ∪ B)

def splits {V : Type*} [DecidableEq V] (S : Finset V) : Finset (Finset V) :=
  S.powerset.filter fun A => A.Nonempty ∧ A ≠ S

def widthOK {V E : Type*} [DecidableEq V] [DecidableEq E] [Fintype E]
    (G : Hypergraph V E) (W : ℕ) (S : Finset V) : Bool :=
  if S.card ≤ 1 then
    decide (S.Nonempty ∧ ∀ v ∈ S, degree G v ≤ W)
  else
    (splits S).attach.sup fun A =>
      let B := S \ A.val
      widthOK G W A.val && widthOK G W B && decide ((boundary G A.val ∪ boundary G B).card ≤ W)
termination_by S.card
decreasing_by
  · apply card_lt_card
    have h := A.property
    simp only [splits, mem_filter, mem_powerset] at h
    exact Finset.ssubset_iff_subset_ne.mpr ⟨h.1, h.2.2⟩
  · apply card_lt_card
    have h := A.property
    simp only [splits, mem_filter, mem_powerset] at h
    obtain ⟨v, hv⟩ := h.2.1
    refine Finset.ssubset_iff_subset_ne.mpr ⟨sdiff_subset, ?_⟩
    intro heq
    have hh : v ∈ S \ A.val := heq.symm ▸ h.1 hv
    exact (mem_sdiff.mp hh).2 hv

def minimumWidth {V E : Type*} [DecidableEq V] [DecidableEq E] [Fintype E]
    (G : Hypergraph V E) (S : Finset V) : Option ℕ :=
  (List.range (Fintype.card E + 1)).find? (fun W => widthOK G W S)

theorem main :
    ∀ {V E : Type*} [DecidableEq V] [DecidableEq E] [Fintype E] (G : Hypergraph V E),
      (∀ parts selected, disjointBlocks parts → selected ⊆ parts →
        charged G parts selected = selected.biUnion (boundary G)) ∧
      (∀ W S, BatchFeasible G W S ↔ BinaryFeasible G W S) ∧
      (∀ W S, widthOK G W S = true ↔ BatchFeasible G W S) ∧
      (∀ S : Finset V, S.Nonempty → ∃ W : ℕ,
        minimumWidth G S = some W ∧ BatchFeasible G W S ∧
          ∀ B < W, ¬BatchFeasible G B S) := by
  sorry

end OMA.S_mo_247852
