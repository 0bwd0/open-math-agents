import Mathlib

/-!
# The stable set is a subgroup

For any sequence of continuous-group-compatible endomorphisms of a
 topological abelian group, the points whose images tend to zero form a
subgroup. This verifies the subgroup assertion in the torus question, without
claiming its density.

Source: https://mathoverflow.net/questions/435364
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_435364

open Filter
open scoped Topology

theorem main : ∀ (A : Type*) [AddCommGroup A] [TopologicalSpace A]
  [IsTopologicalAddGroup A] (f : ℕ → A →+ A),
  ∃ H : AddSubgroup A, ∀ x : A, x ∈ H ↔ Tendsto (fun n => f n x) atTop (𝓝 0) := by sorry

end OMA.S_mo_435364