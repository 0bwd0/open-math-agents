import Mathlib
/-! # Irreducible group representations: algebraic and topological irreducibility
https://mathoverflow.net/questions/418902 -/
namespace OMA.S_mo_418902
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
def Inv (G : Subgroup (H ≃ₗᵢ[ℂ] H)) (V : Submodule ℂ H) : Prop :=
  ∀ g ∈ G, ∀ v ∈ V, g v ∈ V
theorem main : ∀ (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (D : Submodule ℂ H), Dense (D : Set H) → D ≠ ⊤ →
    ∃ G : Subgroup (H ≃ₗᵢ[ℂ] H),
      (∀ V : Submodule ℂ H, Inv G V → IsClosed (V : Set H) → V = ⊥ ∨ V = ⊤) ∧
      Inv G D ∧ D ≠ ⊥ ∧ D ≠ ⊤ := by sorry
end OMA.S_mo_418902
