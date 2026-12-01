import Mathlib

/-! # Extending continuous functions from ∂X to X ∪ ∂X
https://mathoverflow.net/questions/233788

We use the topological structure of the Gromov compactification of a proper
geodesic hyperbolic space: `K` is compact Hausdorff and `X` is its dense
open interior space. The Gromov boundary is the complementary subspace.
The extension argument in fact works for every such compactification.
-/
namespace OMA.S_mo_233788

theorem main : ∀ (K : Type*) [TopologicalSpace K] [CompactSpace K] [T2Space K]
    (X : Set K), IsOpen X → Dense X → ∀ f : C(↥(Xᶜ), ℂ),
      ∃ F : C(K, ℂ), ∀ p : ↥(Xᶜ), F p.val = f p := by sorry

end OMA.S_mo_233788
