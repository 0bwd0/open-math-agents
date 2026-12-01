import Mathlib

/-! # Tensors as multilinear maps
https://mathoverflow.net/questions/132154
-/
namespace OMA.S_mo_132154

open scoped TensorProduct

universe u v w

theorem main : ∀ (K : Type u) [Field K] (V : Type v) (W : Type w)
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    [FiniteDimensional K V] [FiniteDimensional K W],
    ∃ e : (V ⊗[K] W) ≃ₗ[K] (Module.Dual K V →ₗ[K] Module.Dual K W →ₗ[K] K),
      ∀ (v : V) (w : W) (f : Module.Dual K V) (g : Module.Dual K W),
        e (v ⊗ₜ[K] w) f g = f v * g w := by sorry

end OMA.S_mo_132154
