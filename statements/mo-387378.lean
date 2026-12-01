import Mathlib
/-! # Computing (relative) cohomology classes on quotient (vector) space via Hodge theorem
https://mathoverflow.net/questions/387378 -/
namespace OMA.S_mo_387378
open Submodule
noncomputable def phi {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] (W : Submodule ℂ E) : (E ⧸ W) ≃ₗ[ℂ] Wᗮ :=
  W.quotientEquivOfIsCompl Wᗮ W.isCompl_orthogonal
noncomputable def compressed {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [FiniteDimensional ℂ F] (W : Submodule ℂ E) (U : Submodule ℂ F) (q : E →ₗ[ℂ] F) :
    Wᗮ →ₗ[ℂ] Uᗮ := (phi U).toLinearMap ∘ₗ U.mkQ ∘ₗ q ∘ₗ Wᗮ.subtype

theorem main : ∀ (E F G : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [FiniteDimensional ℂ F] [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    [FiniteDimensional ℂ G] (U : Submodule ℂ E) (W : Submodule ℂ F) (T : Submodule ℂ G)
    (p : E →ₗ[ℂ] F) (q : F →ₗ[ℂ] G), q.comp p = 0 → U ≤ W.comap p → W ≤ T.comap q →
    let a := compressed U W p
    let b := compressed W T q
    (∀ x, a (phi U (U.mkQ x)) = phi W (W.mkQ (p x))) ∧
    (∀ y, b (phi W (W.mkQ y)) = phi T (T.mkQ (q y))) ∧ b.comp a = 0 ∧
    (∀ z : Wᗮ, b z = 0 → ∃! h : Wᗮ,
      (a (LinearMap.adjoint a h) + LinearMap.adjoint b (b h) = 0) ∧ z - h ∈ LinearMap.range a) ∧
    (∀ h : Wᗮ, a (LinearMap.adjoint a h) + LinearMap.adjoint b (b h) = 0 ↔
      b h = 0 ∧ LinearMap.adjoint a h = 0) := by sorry
end OMA.S_mo_387378
