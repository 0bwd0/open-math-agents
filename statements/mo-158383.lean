import Mathlib

namespace OMA.S_mo_158383

/-- https://mathoverflow.net/questions/158383
For a continuous representative, an absolute bound on a domain extends
to its closure, including the boundary, with constant one and independently
of the domain. This establishes the pointwise ingredient for the trace
inequality; the existence of a continuous representative for a Sobolev
class is not asserted here. -/
theorem main : ∀ (α : Type) [TopologicalSpace α] (s : Set α) (f : α → ℝ) (hf : Continuous f) (M : ℝ) (hM : ∀ x ∈ s, |f x| ≤ M),
    ∀ x ∈ closure s, |f x| ≤ M := by
  sorry

end OMA.S_mo_158383
