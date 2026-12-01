import Mathlib

namespace OMA.S_mo_209391

/-- https://mathoverflow.net/questions/209391
A compact Hausdorff space cannot have a proper dense subset homeomorphic
to itself. Thus any compact T1 example requested in the question must be
non-Hausdorff. -/
theorem main : ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X] (D : Set X) (hD : Dense D) (e : X ≃ₜ D), D = Set.univ := by
  sorry

end OMA.S_mo_209391
