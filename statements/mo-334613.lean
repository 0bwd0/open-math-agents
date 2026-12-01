import Mathlib
/-! # Calculating Minimum Spanning Trees in Very Big Graphs
https://mathoverflow.net/questions/334613 -/
namespace OMA.S_mo_334613
open Finset
/-- Crossing every nontrivial cut and having n-1 edges characterizes a spanning tree. Edges are oriented by increasing vertex index. -/
def Tree {n : ℕ} (E : Finset (Fin n × Fin n)) : Prop :=
 (∀ e ∈ E, e.1 < e.2) ∧ E.card + 1 = n ∧ ∀ A : Finset (Fin n), A.Nonempty → A ≠ univ → ∃ e ∈ E, ¬ (e.1 ∈ A ↔ e.2 ∈ A)
def MST {n : ℕ} (w : Fin n → Fin n → ℕ) (E : Finset (Fin n × Fin n)) : Prop := Tree E ∧ ∀ F, Tree F → (∑ e ∈ E, w e.1 e.2) ≤ ∑ e ∈ F, w e.1 e.2
def Bounded {n : ℕ} (k : ℕ) (E : Finset (Fin n × Fin n)) := ∀ v, (E.filter fun e => e.1 = v ∨ e.2 = v).card ≤ k
/-- Include all ties for the last available place, so exclusion does not rely on tie-breaking. -/
def Near {n : ℕ} (w : Fin n → Fin n → ℕ) (k : ℕ) (u v : Fin n) := (univ.filter fun t => t ≠ u ∧ w u t < w u v).card < k
theorem main : ∀ (n k : ℕ), 1 < n → 0 < k → k < n → ∀ w : Fin n → Fin n → ℕ, (∀ i j, w i j = w j i) → (∀ i j, i ≠ j → 0 < w i j) → (∃ E, MST w E) → (∀ E, MST w E → Bounded k E) → ∃ E, MST w E ∧ ∀ e ∈ E, Near w k e.1 e.2 ∨ Near w k e.2 e.1 := by sorry
end OMA.S_mo_334613
