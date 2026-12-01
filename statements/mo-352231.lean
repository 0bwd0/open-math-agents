import Mathlib

/-! # Cardinality of the set of continuous functions
https://mathoverflow.net/questions/352231

Sum over all assignments of source opens to target opens. For each assignment,
count the possible images of each point using its open-membership profile.
-/
namespace OMA.S_mo_352231
open TopologicalSpace
universe u v

def ImageChoices {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    (a : Opens Y → Opens X) (x : X) :=
  {y : Y // ∀ V : Opens Y, y ∈ V ↔ x ∈ a V}

theorem main : ∀ (X : Type u) (Y : Type v) [TopologicalSpace X] [TopologicalSpace Y],
    Cardinal.mk C(X, Y) = Cardinal.sum (fun a : Opens Y → Opens X =>
      Cardinal.prod (fun x : X => Cardinal.mk (ImageChoices a x))) := by sorry
end OMA.S_mo_352231
