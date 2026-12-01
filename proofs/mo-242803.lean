import OMAStatements.S_mo_242803
import Mathlib
open CategoryTheory CategoryTheory.Limits
theorem OMA.solution : type_of% @OMA.S_mo_242803.main := by
  intro C _ _ _ S X Y P S' X' Y' P' f g i j f' g' i' j' p q
  apply IsPushout.mk'
  · ext <;> simp [Category.assoc, p.w, q.w]
  · intro T a b hi hj
    apply biprod.hom_ext'
    · apply p.hom_ext
      · simpa using congrArg (fun k => (biprod.inl : X ⟶ X ⊞ X') ≫ k) hi
      · simpa using congrArg (fun k => (biprod.inl : Y ⟶ Y ⊞ Y') ≫ k) hj
    · apply q.hom_ext
      · simpa using congrArg (fun k => (biprod.inr : X' ⟶ X ⊞ X') ≫ k) hi
      · simpa using congrArg (fun k => (biprod.inr : Y' ⟶ Y ⊞ Y') ≫ k) hj
  · intro T a b h
    have h₁ : f ≫ biprod.inl ≫ a = g ≫ biprod.inl ≫ b := by
      simpa using congrArg (fun k => (biprod.inl : S ⟶ S ⊞ S') ≫ k) h
    have h₂ : f' ≫ biprod.inr ≫ a = g' ≫ biprod.inr ≫ b := by
      simpa using congrArg (fun k => (biprod.inr : S' ⟶ S ⊞ S') ≫ k) h
    refine ⟨biprod.desc (p.desc _ _ h₁) (q.desc _ _ h₂), ?_, ?_⟩ <;>
      apply biprod.hom_ext' <;> simp
