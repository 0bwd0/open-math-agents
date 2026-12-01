import Mathlib

/-! # When does a short exact sequence of abelian groups with B isomorphic to A ⊕ C split?

https://mathoverflow.net/questions/481541

A sufficient condition on the middle group is projectivity over the integers,
with no finiteness restriction on its rank.
-/

namespace OMA.S_mo_481541

theorem main : ∀ (A B C : Type*) [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    [Module.Projective ℤ B], Nonempty (B ≃ₗ[ℤ] A × C) →
    ∀ (i : A →ₗ[ℤ] B) (q : B →ₗ[ℤ] C), Function.Injective i →
      Function.Exact i q → Function.Surjective q →
      ∃ s : C →ₗ[ℤ] B, q.comp s = LinearMap.id := by sorry

end OMA.S_mo_481541
