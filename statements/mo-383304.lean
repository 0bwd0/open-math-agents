import Mathlib

/-! # The group of sequences in `G^ℕ` that converge to zero
Source: https://mathoverflow.net/questions/383304
-/
namespace OMA.S_mo_383304

open Filter Topology

/-- The subgroup of null sequences for the product topology. -/
def nullSeq (G : Type*) [AddCommGroup G] [TopologicalSpace G] [DiscreteTopology G] :
    AddSubgroup (ℕ → ℕ → G) where
  carrier := {a | Tendsto a atTop (𝓝 0)}
  zero_mem' := tendsto_const_nhds
  add_mem' := by
    intro a b ha hb
    change Tendsto (fun n => a n + b n) atTop (𝓝 (0 : ℕ → G))
    simpa only [zero_add] using (Filter.Tendsto.add ha hb)
  neg_mem' := by
    intro a ha
    change Tendsto (fun n => -a n) atTop (𝓝 (0 : ℕ → G))
    simpa only [neg_zero] using (Filter.Tendsto.neg ha)

theorem main : ∀ (G : Type*) [AddCommGroup G] [TopologicalSpace G] [DiscreteTopology G],
    Nonempty (nullSeq G ≃+ (ℕ → (ℕ →₀ G))) := by sorry

end OMA.S_mo_383304
