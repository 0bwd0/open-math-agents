import Mathlib
/-! # Pushforwards in Wijsman topology
https://mathoverflow.net/questions/504132 -/
namespace OMA.S_mo_504132
open Set
open scoped ENNReal
abbrev H (X : Type*) [MetricSpace X] := {s : Set X // IsClosed s}
noncomputable def profile {X : Type*} [MetricSpace X] (s : H X) (x : X) : ENNReal :=
  Metric.infEDist x s.val
noncomputable def wijsman (X : Type*) [MetricSpace X] : TopologicalSpace (H X) :=
  TopologicalSpace.induced profile inferInstance
noncomputable def push {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    (f : X → Y) (s : H X) : H Y :=
  ⟨closure (f '' s.val), isClosed_closure⟩
theorem main : ∃ f : ℝ → ℝ, Continuous f ∧
    ¬ @Continuous (H ℝ) (H ℝ) (wijsman ℝ) (wijsman ℝ) (push f) := by sorry
end OMA.S_mo_504132
