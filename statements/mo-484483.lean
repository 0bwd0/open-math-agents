import Mathlib

/-!
# How are ideals that generate isomorphic algebras related?
[Source](https://mathoverflow.net/questions/484483)
-/

namespace OMA.S_mo_484483

abbrev grading (K V : Type*) [Field K] [AddCommGroup V] [Module K V] (n : ℕ) :
    Submodule K (TensorAlgebra K V) :=
  LinearMap.range (TensorAlgebra.ι K : V →ₗ[K] TensorAlgebra K V) ^ n

def mapEquiv {K V : Type*} [Field K] [AddCommGroup V] [Module K V] (g : V ≃ₗ[K] V) :
    TensorAlgebra K V ≃ₐ[K] TensorAlgebra K V :=
  AlgEquiv.ofAlgHom
    (TensorAlgebra.lift K ((TensorAlgebra.ι K).comp g.toLinearMap))
    (TensorAlgebra.lift K ((TensorAlgebra.ι K).comp g.symm.toLinearMap))
    (by
      apply TensorAlgebra.hom_ext
      ext v
      simp)
    (by
      apply TensorAlgebra.hom_ext
      ext v
      simp)

theorem main :
    ∀ (K : Type) [Field K] (V : Type) [AddCommGroup V] [Module K V] [Module.Finite K V]
      (I₁ I₂ : Ideal (TensorAlgebra K V)) [I₁.IsTwoSided] [I₂.IsTwoSided],
      I₁.IsHomogeneous (grading K V) →
      I₂.IsHomogeneous (grading K V) →
      ((∃ φ : (TensorAlgebra K V ⧸ I₁) ≃ₐ[K] (TensorAlgebra K V ⧸ I₂),
          ∀ n : ℕ,
            ((grading K V n).map (Ideal.Quotient.mkₐ K I₁).toLinearMap).map φ.toLinearMap =
              (grading K V n).map (Ideal.Quotient.mkₐ K I₂).toLinearMap) ↔
        ∃ g : V ≃ₗ[K] V,
          I₂ = I₁.map (mapEquiv g : TensorAlgebra K V →+* TensorAlgebra K V)) := by
  sorry

end OMA.S_mo_484483
