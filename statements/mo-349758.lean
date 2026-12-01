import Mathlib

/-!
# Rainbow colouring of a single hyperedge

For a hypergraph consisting of one n-vertex edge, a rainbow colouring with
k colours exists exactly when n≤k. Here colours on the single edge are
represented by an injective map. No general hypergraph bound is claimed.

Source: https://mathoverflow.net/questions/349758
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_349758

theorem main : ∀ n k : ℕ, (∃ c : Fin n → Fin k, Function.Injective c) ↔ n ≤ k := by sorry

end OMA.S_mo_349758