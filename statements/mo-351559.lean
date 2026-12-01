import Mathlib

/-!
# Very basic question about category theory
[Source](https://mathoverflow.net/questions/351559)

Replacing the objects of a symmetric monoidal category `C` by their isomorphism classes
(with morphisms given by morphisms between chosen representatives) produces its skeleton
`Skeleton C`. This operation is well-defined on symmetric monoidal categories: `Skeleton C`
is skeletal and inherits a symmetric monoidal category structure such that the canonical
equivalence `skeletonEquivalence C : Skeleton C ≌ C` is a symmetric monoidal equivalence.
-/

namespace OMA.S_mo_351559

open CategoryTheory

universe u v

theorem main : ∀ (C : Type u) [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C],
    Skeletal (Skeleton C) ∧
    ∃ (m : MonoidalCategory (Skeleton C)),
      letI := m
      ∃ (s : SymmetricCategory (Skeleton C)),
        letI := s
        ∃ (hf : (skeletonEquivalence C).functor.Braided)
          (hi : (skeletonEquivalence C).inverse.Braided),
          letI := hf
          letI := hi
          (skeletonEquivalence C).IsMonoidal := by
  sorry

end OMA.S_mo_351559
