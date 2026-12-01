import Mathlib

/-! # Problem with a proof of Wilson's Profinite groups
https://mathoverflow.net/questions/278869
-/
namespace OMA.S_mo_278869

theorem main : ∀ (F K : Type*) [Field F] [Field K] [Algebra F K] [IsGalois F K]
    (M₁ M₂ : IntermediateField F K) (γ : M₁ ≃ₐ[F] M₂),
    ∃ σ : K ≃ₐ[F] K, ∀ x : M₁, σ (x : K) = (γ x : K) := by sorry

end OMA.S_mo_278869
