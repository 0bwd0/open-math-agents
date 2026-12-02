import Mathlib

/-!
https://mathoverflow.net/questions/27926

For a Stone space and a family of closed subsets, consider continuous maps
to a discrete algebraic closure whose values on each subset belong to its
assigned intermediate field. Each assigned field contains the separable
closure. Does every automorphism over the ground field act on this ring by
postcomposition? We state closure under the proposed operation, using the
standard realization of the absolute Galois group on the algebraic closure.
There is no posted answer on MathOverflow.
Credit: @mjkang-estrella
-/

namespace OMA.S_mo_27926

theorem main : ∀ (K M X ι : Type) [Field K] [Field M] [Algebra K M] [IsAlgClosed M] [Algebra.IsAlgebraic K M]
    [TopologicalSpace M] [DiscreteTopology M] [TopologicalSpace X] [CompactSpace X]
    [T2Space X] [TotallyDisconnectedSpace X] (S : ι → Set X) (_ : ∀ i, IsClosed (S i))
    (E : ι → IntermediateField K M) (_ : ∀ i, separableClosure K M ≤ E i)
    (f : C(X,M)), (∀ i, Set.MapsTo f (S i) (E i)) → ∀ g : M ≃ₐ[K] M,
      Continuous (g ∘ f) ∧ ∀ i, Set.MapsTo (g ∘ f) (S i) (E i) := by sorry

end OMA.S_mo_27926
