import Mathlib
/-! # Is this set, defined in terms of an irreducible representation, closed under inverses?
https://mathoverflow.net/questions/459505 -/
namespace OMA.S_mo_459505
abbrev Aut (n : ℕ) := (Fin n → ℂ) ≃ₗ[ℂ] (Fin n → ℂ)
def level {n : ℕ} (H : Subgroup (Aut n)) : ℕ → Set (Aut n)
  | 0 => H
  | r+1 => {g | ∀ h ∈ H, g * h * g⁻¹ ∈ level H r}
theorem main : ∀ (n : ℕ), 0 < n → ∀ (H : Subgroup (Aut n)), Finite H →
    (∀ W : Submodule ℂ (Fin n → ℂ), (∀ g ∈ H, ∀ v ∈ W, g v ∈ W) → W = ⊥ ∨ W = ⊤) →
    ∀ r (g : Aut n), g ∈ level H r → g⁻¹ ∈ level H r := by sorry
end OMA.S_mo_459505
