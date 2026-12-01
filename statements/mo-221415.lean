import Mathlib

/-! # Weakest topology on curves of ℝ² that makes length continuous
https://mathoverflow.net/questions/221415
-/
namespace OMA.S_mo_221415

abbrev Curve := C(unitInterval, EuclideanSpace ℝ (Fin 2))

/-- Extended arclength: the supremum of polygonal lengths along the curve. -/
noncomputable def arcLength (c : Curve) : ENNReal := eVariationOn c Set.univ

/-- Pull back the usual topology of the extended nonnegative reals by arclength. -/
noncomputable def lengthTopology : TopologicalSpace Curve := TopologicalSpace.induced arcLength inferInstance

theorem main :
    (∀ t : TopologicalSpace Curve, @Continuous _ _ t _ arcLength ↔ t ≤ lengthTopology) ∧
    (∀ c d : Curve, @nhds _ lengthTopology c = @nhds _ lengthTopology d ↔
      arcLength c = arcLength d) := by sorry

end OMA.S_mo_221415
