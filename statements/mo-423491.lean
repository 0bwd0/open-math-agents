import Mathlib

/-!
# Intersection of plane with Segre
[Source](https://mathoverflow.net/questions/423491)
-/

namespace OMA.S_mo_423491

open scoped TensorProduct

theorem main : ∀ (M N k : ℕ), 2 ≤ M → 2 ≤ N → 1 ≤ k → k ≤ M - 1 →
    ∀ (W : Submodule ℂ ((Fin M → ℂ) ⊗[ℂ] (Fin N → ℂ))),
      Module.finrank ℂ W = (M - 1) * (N - 1) + k →
      ∃ (H : Submodule ℂ (Fin M → ℂ)) (v : Fin N → ℂ),
        v ≠ 0 ∧ Module.finrank ℂ H = k ∧ ∀ h ∈ H, h ⊗ₜ[ℂ] v ∈ W := by
  sorry

end OMA.S_mo_423491
