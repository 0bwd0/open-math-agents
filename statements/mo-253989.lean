import Mathlib

/-!
# Inverse and implicit function theorems with domain
[Source](https://mathoverflow.net/questions/253989)
-/

namespace OMA.S_mo_253989

theorem main :
    ∀ {𝕜 : Type*} [RCLike 𝕜]
      {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
      (D : Submodule 𝕜 X) (A : D →ₗ[𝕜] X)
      (U : Set X) (_ : IsOpen U) (b : X → X) (_ : AnalyticOnNhd 𝕜 b U)
      (x₀ : D) (_ : (x₀ : X) ∈ U)
      (_ : Function.Injective (fun x : D => A x + fderiv 𝕜 b (x₀ : X) (x : X)))
      (R : X →L[𝕜] X) (hRD : ∀ y : X, R y ∈ D)
      (_ : ∀ y : X, A ⟨R y, hRD y⟩ + fderiv 𝕜 b (x₀ : X) (R y) = y),
      ∃ (V : Set X) (Ψ : X → X),
        IsOpen V ∧
        A x₀ + b (x₀ : X) ∈ V ∧
        AnalyticOnNhd 𝕜 Ψ V ∧
        ∃ (hΨD : ∀ y ∈ V, Ψ y ∈ D),
          (∀ y ∈ V, Ψ y ∈ U) ∧
          (∀ y (hy : y ∈ V), A ⟨Ψ y, hΨD y hy⟩ + b (Ψ y) = y) ∧
          Ψ (A x₀ + b (x₀ : X)) = (x₀ : X) := by
  sorry

end OMA.S_mo_253989
