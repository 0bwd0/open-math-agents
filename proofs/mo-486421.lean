import OMAStatements.S_mo_486421
import Mathlib

open CategoryTheory AlgebraicGeometry OMA.S_mo_486421

theorem OMA.solution : type_of% @OMA.S_mo_486421.main := by
  intro S X X' f Z inst F _
  constructor
  · intro y b a
    let x : CostructuredArrow F (Over.mk f) := CostructuredArrow.mk (F.map a ≫ y.hom)
    refine ⟨x, rfl, CostructuredArrow.homMk a rfl, ?_⟩
    change a = eqToHom rfl ≫ a
    simp
  · intro x y z g k a ha
    change z.left ⟶ x.left at a
    change a ≫ g.left = k.left at ha
    have hw : F.map a ≫ x.hom = z.hom := by
      calc
        F.map a ≫ x.hom = F.map a ≫ (F.map g.left ≫ y.hom) := by rw [CostructuredArrow.w g]
        _ = (F.map a ≫ F.map g.left) ≫ y.hom := by simp [Category.assoc]
        _ = F.map (a ≫ g.left) ≫ y.hom := by rw [← F.map_comp]
        _ = F.map k.left ≫ y.hom := by rw [ha]
        _ = z.hom := CostructuredArrow.w k
    refine ⟨CostructuredArrow.homMk a hw, ⟨rfl, ?_⟩, ?_⟩
    · apply CostructuredArrow.hom_ext
      exact ha
    · intro l hl
      apply CostructuredArrow.hom_ext
      exact hl.1
