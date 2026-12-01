import Mathlib

/-! # Abstract-group isomorphisms between linear algebraic groups
https://mathoverflow.net/questions/414289

A sufficient circumstance is that both groups are vector groups. For a finite
 dimensional rational vector space V the associated additive algebraic group
 has functor of points A ↦ A ⊗[ℚ] V. The conclusion gives an isomorphism on
 these functors, inducing the prescribed abstract isomorphism on rational points.
-/
namespace OMA.S_mo_414289
open scoped TensorProduct
open TensorProduct

theorem main : ∀ (V W : Type) [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
    [AddCommGroup W] [Module ℚ W] [FiniteDimensional ℚ W]
    [Nontrivial V] [Nontrivial W] (e : V ≃+ W),
    ∃ F : ∀ (A : Type) [CommRing A] [Algebra ℚ A], (A ⊗[ℚ] V) ≃ₗ[A] (A ⊗[ℚ] W),
      (∀ v : V, F ℚ (1 ⊗ₜ[ℚ] v) = 1 ⊗ₜ[ℚ] e v) ∧
      (∀ (A B : Type) [CommRing A] [CommRing B] [Algebra ℚ A] [Algebra ℚ B]
        (f : A →ₐ[ℚ] B) (x : A ⊗[ℚ] V),
        F B (TensorProduct.map f.toLinearMap (LinearMap.id : V →ₗ[ℚ] V) x) =
          TensorProduct.map f.toLinearMap (LinearMap.id : W →ₗ[ℚ] W) (F A x)) := by sorry
end OMA.S_mo_414289
