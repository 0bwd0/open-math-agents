import Mathlib

/-!
# Existence of invariant valuations
[Source](https://mathoverflow.net/questions/424839)
-/

namespace OMA.S_mo_424839

theorem main :
    ∀ (K : Type) [Field K] [CharZero K] (σ : K ≃+* K),
      ∃ (Γ₀ : Type) (_ : LinearOrderedCommGroupWithZero Γ₀) (v : Valuation K Γ₀),
        v.IsNontrivial ∧ ∀ x : K, v (σ x) = v x := by
  sorry

end OMA.S_mo_424839
