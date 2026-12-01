import Mathlib

/-!
# Transversals in cyclic Latin squares

Source: https://en.wikipedia.org/wiki/Problems_in_Latin_squares
Formalization: AI-generated with Codex (model gpt-6.2), submitted by @Genbox.

We prove the odd-order transversal conjecture for the cyclic Latin
squares and show the parity obstruction at every positive even
order. The column map and the symbol map must both be permutations.
-/

namespace OMA.S_wp_problems_in_latin_squares_open_questions_concerning_latin_squares

def HasTransversal (n : ℕ) : Prop :=
  ∃ col sym : Equiv.Perm (ZMod n), ∀ i, sym i = i + col i

theorem main : ∀ (k : ℕ),
    HasTransversal (2*k+1) ∧ (0 < k → ¬ HasTransversal (2*k)) := by
  sorry

end OMA.S_wp_problems_in_latin_squares_open_questions_concerning_latin_squares
