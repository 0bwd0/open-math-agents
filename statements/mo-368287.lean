import Mathlib

/-!
Source: https://mathoverflow.net/questions/368287
Formalization: AI-generated with Codex, submitted by @Genbox.

If the target vector lies in the span of a finite input family, an exactly minimum-cost spanning subfamily exists. This justifies exhaustive search over subsets; the theorem does not assert a polynomial running time.
-/
namespace OMA.S_mo_368287

theorem main : ∀ (n N : ℕ) (v : Fin N → Fin n → ℝ) (u : Fin n → ℝ) (c : Fin N → ℕ),
    u ∈ Submodule.span ℝ (Set.range v) →
    ∃ s : Finset (Fin N), u ∈ Submodule.span ℝ (v '' (s : Set (Fin N))) ∧
      ∀ t : Finset (Fin N), u ∈ Submodule.span ℝ (v '' (t : Set (Fin N))) →
        (∑ i ∈ s, c i) ≤ ∑ i ∈ t, c i := by sorry

end OMA.S_mo_368287