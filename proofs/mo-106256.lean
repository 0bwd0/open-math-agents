import OMAStatements.S_mo_106256
import Mathlib

open OMA.S_mo_106256

private lemma det_orbit (M N : Matrix (Fin 2) (Fin 2) ℂ) (h : N ∈ orbit M) : N.det = M.det := by
  obtain ⟨g, rfl⟩ := h
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.SpecialLinearGroup.det_coe,
    Matrix.SpecialLinearGroup.det_coe, one_mul, mul_one]

theorem OMA.solution : type_of% @OMA.S_mo_106256.main := by
  constructor
  · intro h
    have hmem : (!![1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) ℂ) ∈ sl2 := by
      simp [sl2, Matrix.trace_fin_two]
    rw [← h] at hmem
    have hsub : closure (orbit !![0, 0; 1, 0]) ⊆ {M : Matrix (Fin 2) (Fin 2) ℂ | M.det = 0} := by
      apply closure_minimal
      · intro N hN
        rw [Set.mem_setOf_eq, det_orbit _ _ hN]
        simp [Matrix.det_fin_two]
      · exact isClosed_eq (continuous_id.matrix_det) continuous_const
    have := hsub hmem
    simp [Matrix.det_fin_two] at this
  · intro h
    have hmem : (0 : Matrix (Fin 2) (Fin 2) ℂ) ∈ {N | ∃ c : ℂ, N = c • !![1, 0; 0, -1]} :=
      ⟨0, by simp⟩
    rw [← h] at hmem
    have := det_orbit _ _ hmem
    simp [Matrix.det_fin_two] at this
