import Mathlib

/-! # Partitions of unity with arbitrary Lip-constants
https://mathoverflow.net/questions/347833 -/
namespace OMA.S_mo_347833

theorem main : ∀ (X ι : Type) [MetricSpace X] [CompactSpace X]
    (U : ι → Set X), (∀ i, IsOpen (U i)) → (⋃ i, U i) = Set.univ →
    ∀ (F : PartitionOfUnity ι X) (L : NNReal), F.IsSubordinate U → 0 < L →
    (∀ i, LipschitzWith L (F i)) →
    (∃ i, ∀ K : NNReal, LipschitzWith K (F i) → L ≤ K) →
    ∀ c : NNReal, 0 < c → ∃ G : PartitionOfUnity ι X,
      G.IsSubordinate U ∧ ∀ i, LipschitzWith (L / c) (G i) := by sorry

end OMA.S_mo_347833
