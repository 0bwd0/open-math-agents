import Mathlib
/-! # Question on external tensor product
https://mathoverflow.net/questions/364813

We state the algebraic implication for arbitrary groups: no smoothness or admissibility is needed.
-/
namespace OMA.S_mo_364813
open scoped TensorProduct
 theorem main : ∀ (K G H A B C D : Type*) [Field K] [Group G] [Group H]
    [AddCommGroup A] [Module K A] [AddCommGroup B] [Module K B]
    [AddCommGroup C] [Module K C] [AddCommGroup D] [Module K D]
    (r : Representation K G A) (s : Representation K H B)
    (p : Representation K G C) (q : Representation K H D),
    (∀ f : A →ₗ[K] C, (∀ g x, f (r g x) = p g (f x)) → f = 0) →
    ∀ F : A ⊗[K] B →ₗ[K] C ⊗[K] D,
      (∀ g h z, F (TensorProduct.map (r g) (s h) z) = TensorProduct.map (p g) (q h) (F z)) → F = 0 := by sorry
end OMA.S_mo_364813
