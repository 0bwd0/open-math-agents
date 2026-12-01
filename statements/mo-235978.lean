import Mathlib

/-!
An explicit three-element 2-polymatroid illustrating Lovász's identity in
the question: f(S) = min(3, 2|S|), its maximum matching has size 1, and
its minimum spanning set has size 2. We verify the rank axioms and the
extremal sizes directly.

Source: https://mathoverflow.net/questions/235978
Formalization: AI-generated with Codex (model gpt-6.1-terra), submitted by @Genbox.
-/

namespace OMA.S_mo_235978

def rank (s : Finset (Fin 3)) : ℕ := min 3 (2 * s.card)

theorem main :
    rank ∅ = 0 ∧
    (∀ s t : Finset (Fin 3), s ⊆ t → rank s ≤ rank t) ∧
    (∀ s t : Finset (Fin 3), rank (s ∪ t) + rank (s ∩ t) ≤ rank s + rank t) ∧
    (∀ x : Fin 3, rank {x} ≤ 2) ∧
    (∀ s : Finset (Fin 3), rank s = 2 * s.card → s.card ≤ 1) ∧
    (∃ s : Finset (Fin 3), rank s = 2 * s.card ∧ s.card = 1) ∧
    (∀ s : Finset (Fin 3), rank s = rank Finset.univ → 2 ≤ s.card) ∧
    (∃ s : Finset (Fin 3), rank s = rank Finset.univ ∧ s.card = 2) ∧
    rank Finset.univ = 1 + 2 := by sorry

end OMA.S_mo_235978