import OMAStatements.S_mo_242399
import Mathlib

open AlgebraicGeometry CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_242399.main := by
  intro k _ _ X Y pX pY f _ _ K L Kbar _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ x _ y _ hxy σ
  rw [Category.assoc, Category.assoc, hxy, ← Category.assoc, ← Category.assoc]
  congr 1
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  congr 2
  ext a
  simp [← IsScalarTower.algebraMap_apply K L Kbar]
