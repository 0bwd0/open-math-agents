import OMAStatements.S_mo_286138
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_286138.main := by
  intro G _
  refine ⟨FreeGroup G, inferInstance, inferInstance, (FreeGroup.lift (id : G → G)).ker,
    inferInstance, inferInstance, ⟨QuotientGroup.quotientKerEquivOfSurjective _ ?_⟩⟩
  intro g
  exact ⟨FreeGroup.of g, by simp⟩
