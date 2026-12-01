import OMAStatements.S_mo_124832
import Mathlib
open CategoryTheory CategoryTheory.Limits
theorem OMA.solution : type_of% @OMA.S_mo_124832.main := by
  intro C D E _ _ _ F
  constructor
  · intro h
    let _ : ∀ H : D ⥤ C, F.HasPointwiseLeftKanExtension H := fun H e => inferInstanceAs (HasColimit (CostructuredArrow.proj F e ⋙ H))
    refine ⟨F.lan, ⟨F.lanAdjunction C⟩, ?_⟩
    intro H e
    exact ⟨(Functor.isPointwiseLeftKanExtensionOfIsLeftKanExtension (F.leftKanExtension H) (F.leftKanExtensionUnit H) e).isoColimit⟩
  · intro h
    let _ : ∀ H : D ⥤ C, F.HasPointwiseRightKanExtension H := fun H e => inferInstanceAs (HasLimit (StructuredArrow.proj e F ⋙ H))
    refine ⟨F.ran, ⟨F.ranAdjunction C⟩, ?_⟩
    intro H e
    exact ⟨F.ranObjObjIsoLimit H e⟩
