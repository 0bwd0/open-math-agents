import Mathlib
/-! # Commutator of tensor amplifications on its natural domain
https://mathoverflow.net/questions/482889 -/
namespace OMA.S_mo_482889
open scoped InnerProductSpace
variable {E F H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [NormedAddCommGroup F] [InnerProductSpace ℂ F] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
/-- A realization of the Hilbert tensor product by its total elementary tensors. -/
structure TensorModel (E F H : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [NormedAddCommGroup F] [InnerProductSpace ℂ F] [NormedAddCommGroup H] [InnerProductSpace ℂ H] where
  t : E →L[ℂ] F →L[ℂ] H
  gram : ∀ a b c d, ⟪t a b, t c d⟫_ℂ = ⟪a,c⟫_ℂ * ⟪b,d⟫_ℂ
  total : ∀ h : H, (∀ a b, ⟪t a b,h⟫_ℂ = 0) → h = 0
noncomputable def hull {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] (s : Set X) := (Submodule.span ℂ s).topologicalClosure
noncomputable def leftG (T : TensorModel E F H) {D : Submodule ℂ E} (A : D →ₗ[ℂ] E) := hull {p : H × H | ∃ (a : D) (b : F), p = (T.t a b, T.t (A a) b)}
noncomputable def rightG (T : TensorModel E F H) {D : Submodule ℂ F} (B : D →ₗ[ℂ] F) := hull {p : H × H | ∃ (a : E) (b : D), p = (T.t a b, T.t a (B b))}
def Closable {D : Submodule ℂ E} (A : D →ₗ[ℂ] E) := ∀ y : E, (0,y) ∈ hull {p : E × E | ∃ a : D, p = (a.val,A a)} → y = 0
theorem main : ∀ {E F H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (T : TensorModel E F H) (D : Submodule ℂ E) (K : Submodule ℂ F) (A : D →ₗ[ℂ] E) (B : K →ₗ[ℂ] F), Dense (D : Set E) → Dense (K : Set F) → Closable A → Closable B → ∀ x l r u v : H, (x,l) ∈ leftG T A → (l,u) ∈ rightG T B → (x,r) ∈ rightG T B → (r,v) ∈ leftG T A → u = v := by sorry
end OMA.S_mo_482889
