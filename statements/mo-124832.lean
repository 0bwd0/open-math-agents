import Mathlib
/-! # Constructing pointwise Kan extensions as adjoints to some functor
https://mathoverflow.net/questions/124832 -/
namespace OMA.S_mo_124832
open CategoryTheory CategoryTheory.Limits
universe u v w a b c
theorem main : ∀ {C : Type u} {D : Type v} {E : Type w} [Category.{a} C] [Category.{b} D] [Category.{c} E] (F : D ⥤ E),
    (∀ [h : ∀ e : E, HasColimitsOfShape (CostructuredArrow F e) C],
      ∃ S : (D ⥤ C) ⥤ (E ⥤ C), Nonempty (S ⊣ (Functor.whiskeringLeft D E C).obj F) ∧
        ∀ (H : D ⥤ C) (e : E), Nonempty ((S.obj H).obj e ≅ colimit (CostructuredArrow.proj F e ⋙ H))) ∧
    (∀ [h : ∀ e : E, HasLimitsOfShape (StructuredArrow e F) C],
      ∃ P : (D ⥤ C) ⥤ (E ⥤ C), Nonempty ((Functor.whiskeringLeft D E C).obj F ⊣ P) ∧
        ∀ (H : D ⥤ C) (e : E), Nonempty ((P.obj H).obj e ≅ limit (StructuredArrow.proj e F ⋙ H))) := by sorry
end OMA.S_mo_124832
