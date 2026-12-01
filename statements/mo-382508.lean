import Mathlib

/-!
# Star graphs as bounded-diameter examples

The star on n+1 vertices is a simple graph in which every pair of distinct
vertices is adjacent or has a common neighbor. Its center has n neighbors
and each noncenter vertex has only the center as a neighbor, as specified by
the adjacency relation. This is a deterministic diameter-at-most-two
example; it does not construct a random graph distribution.

Source: https://mathoverflow.net/questions/382508
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_382508

def star (n : ℕ) : SimpleGraph (Fin (n+1)) where
  Adj x y := (x=0 ∧ y≠0) ∨ (y=0 ∧ x≠0)
  symm := ⟨by intro x y h; rcases h with h | h <;> tauto⟩
  loopless := ⟨by intro x h; rcases h with h | h <;> tauto⟩

theorem main : ∀ (n : ℕ) (x y : Fin (n+1)), x≠y →
  (star n).Adj x y ∨ ∃ z, (star n).Adj x z ∧ (star n).Adj z y := by sorry

end OMA.S_mo_382508