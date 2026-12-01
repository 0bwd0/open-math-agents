import Mathlib

/-! # Which Hyperspace Topologies Yield Topological Lattices?
https://mathoverflow.net/questions/180654

Give all closed sets, including the empty set, the topology inherited from the
product of discrete two-point spaces via membership at each point.
-/
namespace OMA.S_mo_180654

open TopologicalSpace

noncomputable def indicator {X : Type*} [TopologicalSpace X] (F : Closeds X) (x : X) : Bool :=
  @decide (x ∈ F) (Classical.propDecidable _)

noncomputable def pointwise (X : Type*) [TopologicalSpace X] : TopologicalSpace (Closeds X) :=
  TopologicalSpace.induced indicator inferInstance

theorem main : ∀ (X : Type*) [TopologicalSpace X],
    letI := pointwise X
    Continuous (fun p : Closeds X × Closeds X => p.1 ⊔ p.2) ∧
    Continuous (fun p : Closeds X × Closeds X => p.1 ⊓ p.2) := by sorry

end OMA.S_mo_180654
