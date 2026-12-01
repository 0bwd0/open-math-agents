import Mathlib
/-! # What's the topology on the mapping space Map_H(G,Y) when G is not finite?
https://mathoverflow.net/questions/219890
-/
namespace OMA.S_mo_219890
open Set
variable {G Y I : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace Y]
/-- Continuous equivariant maps, with the subspace compact-open topology. -/
abbrev Maps (H : Subgroup G) [MulAction H Y] :=
  {f : C(G,Y) // ∀ (h : H) (g : G), f (h.val * g) = h • f g}
/-- The coordinates pass the open-set gluing test across cosets. -/
def Good (H : Subgroup G) [MulAction H Y] (d : H × I ≃ G) (y : I → Y) :=
  ∀ U : Set Y, IsOpen U → IsOpen (d '' {p : H × I | p.1 • y p.2 ∈ U})
/-- Compact tests on tuples; one test can constrain infinitely many coordinates. -/
def coordTopology (H : Subgroup G) [MulAction H Y] (d : H × I ≃ G) :
    TopologicalSpace {y : I → Y // Good H d y} :=
  TopologicalSpace.generateFrom {S | ∃ (K : Set G) (U : Set Y), IsCompact K ∧ IsOpen U ∧
    S = {y | ∀ p : H × I, d p ∈ K → p.1 • y.val p.2 ∈ U}}
theorem main : ∀ (G Y I : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [TopologicalSpace Y] (H : Subgroup G), IsClosed (H : Set G) →
    ∀ [MulAction H Y] [ContinuousSMul H Y] (b : I → G) (d : H × I ≃ G),
    (∀ p : H × I, d p = p.1.val * b p.2) →
    letI := coordTopology (Y := Y) H d
    ∃ e : Maps (Y := Y) H ≃ₜ {y : I → Y // Good H d y},
      ∀ f i, (e f).val i = f.val (b i) := by sorry
end OMA.S_mo_219890
