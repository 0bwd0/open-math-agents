import Mathlib

namespace OMA.S_mo_300735

/-- The common-support step behind the `ℓ¹(Γ)` observation in MathOverflow
300735: if a family lies in the product-topology closure of a countable
family of countably supported functions, then all its members vanish off
one countable set. This does not prove the Banach-space characterization or
construct the complemented copy of `ℓ¹`.
Formalization: AI-generated with Codex, submitted by @Genbox. -/
theorem main : ∀ (Γ : Type*) (D M : Set (Γ → ℝ)), D.Countable →
    (∀ f ∈ D, (Function.support f).Countable) → M ⊆ closure D →
    ∃ S : Set Γ, S.Countable ∧ ∀ f ∈ M, ∀ i ∉ S, f i = 0 := by
  sorry

end OMA.S_mo_300735