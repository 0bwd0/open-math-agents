import OMAStatements.S_mo_223444
import Mathlib

open scoped TensorProduct

theorem OMA.solution : type_of% @OMA.S_mo_223444.main := by
  intro W V M N ι κ _ _ _ _ _ _ _ _ _ _ _ b c
  classical
  let e₁ : M ⊗[V] N ≃ₗ[V] (ι →₀ V) ⊗[V] N :=
    TensorProduct.congr b.repr (LinearEquiv.refl V N)
  let e₂ : (ι →₀ V) ⊗[V] N ≃ₗ[V] (ι →₀ (V ⊗[V] N)) :=
    TensorProduct.finsuppLeft V V V N ι
  let e₃ : (ι →₀ (V ⊗[V] N)) ≃ₗ[V] (ι →₀ N) :=
    Finsupp.mapRange.linearEquiv (TensorProduct.lid V N)
  let eV : M ⊗[V] N ≃ₗ[W] (ι →₀ N) :=
    (e₁.trans (e₂.trans e₃)).restrictScalars W
  let e₄ : (ι →₀ N) ≃ₗ[W] (ι →₀ (κ →₀ W)) :=
    Finsupp.mapRange.linearEquiv c.repr
  let e₅ : (ι →₀ (κ →₀ W)) ≃ₗ[W] ((ι × κ) →₀ W) :=
    (Finsupp.curryLinearEquiv W).symm
  let e : M ⊗[V] N ≃ₗ[W] ((ι × κ) →₀ W) :=
    eV.trans (e₄.trans e₅)
  refine ⟨Module.Basis.ofRepr e, fun i j => ?_⟩
  change e.symm (Finsupp.single (i, j) 1) = b i ⊗ₜ[V] c j
  apply e.injective
  rw [e.apply_symm_apply]
  symm
  change (Finsupp.curryLinearEquiv W).symm
    ((Finsupp.mapRange.linearEquiv c.repr)
      ((Finsupp.mapRange.linearEquiv (TensorProduct.lid V N))
        (TensorProduct.finsuppLeft V V V N ι
          (TensorProduct.congr b.repr (LinearEquiv.refl V N) (b i ⊗ₜ[V] c j))))) =
    Finsupp.single (i, j) 1
  rw [TensorProduct.congr_tmul, b.repr_self, LinearEquiv.refl_apply,
    TensorProduct.finsuppLeft_apply_tmul, Finsupp.sum_single_index (by simp)]
  simp only [Finsupp.mapRange.linearEquiv_apply, Finsupp.mapRange_single,
    TensorProduct.lid_tmul, one_smul, c.repr_self]
  apply (Finsupp.curryLinearEquiv W).injective
  rw [LinearEquiv.apply_symm_apply]
  exact (Finsupp.curry_single (i, j) (1 : W)).symm
