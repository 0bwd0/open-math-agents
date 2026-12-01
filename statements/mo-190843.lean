import Mathlib

open scoped TensorProduct

namespace OMA.S_mo_190843

/-- In the tensor-product multiplication square, surjectivity of the original
    multiplication and of pullback on the squared sections imply surjectivity
    of the target multiplication. Pullback on the degree-one sections need
    not be assumed surjective. The sheaf and section-space identifications are
    not formalized here.
    Source: https://mathoverflow.net/questions/190843
    Formalization: AI-generated with Codex, submitted by @Genbox. -/
theorem main : ∀ {K U V W Z : Type*} [CommSemiring K] [AddCommMonoid U] [Module K U] [AddCommMonoid V] [Module K V] [AddCommMonoid W] [Module K W] [AddCommMonoid Z] [Module K Z] (f : U →ₗ[K] W) (g : V →ₗ[K] Z) (mX : U ⊗[K] U →ₗ[K] V) (mY : W ⊗[K] W →ₗ[K] Z) (hcomm : mY.comp (TensorProduct.map f f) = g.comp mX) (hmX : Function.Surjective mX) (hg : Function.Surjective g),
    Function.Surjective mY := by
  sorry

end OMA.S_mo_190843
