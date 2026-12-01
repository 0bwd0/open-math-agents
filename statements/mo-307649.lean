import Mathlib
/-! # Is a relatively weakly compact subset of W¹,¹(Ω) metrizable?
https://mathoverflow.net/questions/307649

We state the general separable normed space result, applicable to W¹,¹(Ω)
by its graph realization inside a finite product of separable L¹ spaces.
-/
namespace OMA.S_mo_307649
open TopologicalSpace
/-- The weak topology, defined by evaluation on all bounded linear functionals. -/
def weak (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] : TopologicalSpace E :=
  TopologicalSpace.induced (fun x : E => fun f : E →L[ℝ] ℝ => f x) inferInstance

theorem main : ∀ (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [SeparableSpace E]
    (S : Set E), @IsCompact E (weak E) (@closure E (weak E) S) →
    @MetrizableSpace S (TopologicalSpace.induced Subtype.val (weak E)) := by sorry
end OMA.S_mo_307649
