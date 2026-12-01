import Mathlib

/-!
Source: https://mathoverflow.net/questions/408210
Formalization: AI-generated with Codex, submitted by @Genbox.

For the countably infinite-dimensional space of finitely supported complex
sequences, the functional summing all coordinates is not a finite linear
combination of coordinate functionals. Thus a coordinate dual family need
not be a basis of the full algebraic dual. The representation-theoretic
duality theorem itself is not formalized.
-/

namespace OMA.S_mo_408210

theorem main : ∀ (s : Finset ℕ) (c : ℕ → ℂ), ∃ v : ℕ →₀ ℂ,
    v.sum (fun _ a => a) ≠ ∑ i ∈ s, c i * v i := by
  sorry

end OMA.S_mo_408210