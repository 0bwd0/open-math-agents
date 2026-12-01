import Mathlib

/-!
# Tensor of Relative Bases
[Source](https://mathoverflow.net/questions/223444)
-/

namespace OMA.S_mo_223444

open scoped TensorProduct

theorem main :
    ∀ {W V M N ι κ : Type*}
      [CommRing W] [CommRing V] [Algebra W V]
      [AddCommGroup M] [Module V M] [Module W M] [IsScalarTower W V M]
      [AddCommGroup N] [Module V N] [Module W N] [IsScalarTower W V N]
      (b : Module.Basis ι V M) (c : Module.Basis κ W N),
      ∃ d : Module.Basis (ι × κ) W (M ⊗[V] N),
        ∀ i j, d (i, j) = b i ⊗ₜ[V] c j := by
  sorry

end OMA.S_mo_223444
