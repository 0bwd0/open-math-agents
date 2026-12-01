import Mathlib

/-! # Finite trees with forests realizing all partitions
https://mathoverflow.net/questions/397320

An inclusion-exclusion criterion using just the numbers of connected vertex sets
of each size available after forbidding a vertex set. Parts are indexed to allow
repetitions. A cover by blocks of prescribed sizes summing to n is automatically
a partition; cutting between its connected blocks gives the required forest.
-/
namespace OMA.S_mo_397320
open Finset
noncomputable def pieces {n : ℕ} (G : SimpleGraph (Fin n)) (r : ℕ) : Finset (Finset (Fin n)) := by
  classical
  exact univ.filter fun s => s.card = r ∧ (G.induce (s : Set (Fin n))).Connected

noncomputable def available {n : ℕ} (G : SimpleGraph (Fin n)) (r : ℕ) (t : Finset (Fin n)) : ℕ :=
  ((pieces G r).filter fun s => Disjoint s t).card

def Universal {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∀ (k : ℕ) (a : Fin k → ℕ), (∀ i, 0 < a i) → (∑ i, a i) = n →
    ∃ b : Fin k → Finset (Fin n), (∀ i, b i ∈ pieces G (a i)) ∧ univ.biUnion b = univ

theorem main : ∀ {n : ℕ}, 0 < n → ∀ (G : SimpleGraph (Fin n)), G.IsTree →
    (Universal G ↔ ∀ (k : ℕ) (a : Fin k → ℕ), (∀ i, 0 < a i) → (∑ i, a i) = n →
      0 < ∑ t : Finset (Fin n), (-1 : ℤ)^t.card * ∏ i, (available G (a i) t : ℤ)) := by sorry
end OMA.S_mo_397320
