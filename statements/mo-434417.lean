import Mathlib

/-!
# The matrix representation of an interval graph
[Source](https://mathoverflow.net/questions/434417)
-/

namespace OMA.S_mo_434417

/-- A simple graph on `Fin n` is an interval graph if its vertices can be represented
by nonempty closed real intervals such that two distinct vertices are adjacent if and
only if their intervals intersect. -/
def IsIntervalGraph {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∃ a b : Fin n → ℝ, (∀ v, a v ≤ b v) ∧
    ∀ u v, u ≠ v → (G.Adj u v ↔ (Set.Icc (a u) (b u) ∩ Set.Icc (a v) (b v)).Nonempty)

theorem main : ∀ (n c : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    (IsIntervalGraph G ∧ G.Colorable c) ↔
      ∃ σ : Equiv.Perm (Fin n),
        (∀ i j k : Fin n, i < j → j < k →
          G.adjMatrix ℕ (σ i) (σ k) ≤ G.adjMatrix ℕ (σ i) (σ j)) ∧
        (∀ j : Fin n,
          1 + ∑ i ∈ Finset.univ.filter (· < j), G.adjMatrix ℕ (σ i) (σ j) ≤ c) := by
  sorry

end OMA.S_mo_434417
