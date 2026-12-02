import OMAStatements.S_mo_242752
import Mathlib

open OMA.S_mo_242752 in
theorem OMA.solution : type_of% @OMA.S_mo_242752.main := by
  intro P _ _ _ ι _ _ A _ _
  let e := (WithLp.linearEquiv 2 ℝ (P → ℝ)).symm
  let v : ι → EuclideanSpace ℝ P := fun i => e (indicatorVector (A i))
  have hv : LinearIndependent ℝ v ↔ LinearIndependent ℝ (indicatorVector ∘ A) :=
    LinearMap.linearIndependent_iff e.toLinearMap (LinearEquiv.ker e)
  have hg : Matrix.gram ℝ v = (intersectionMatrix A).map (Int.castRingHom ℝ) := by
    ext i j
    simp [Matrix.gram_apply, v, e, intersectionMatrix, indicatorVector, PiLp.inner_apply]
  have hd := RingHom.map_det (Int.castRingHom ℝ) (intersectionMatrix A)
  rw [RingHom.mapMatrix_apply] at hd
  rw [← hv, ← Matrix.det_gram_ne_zero_iff_linearIndependent, hg, ← hd]
  simp
