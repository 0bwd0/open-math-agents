import OMAStatements.S_mo_395499
import Mathlib

open scoped NNReal ENNReal Matrix.Norms.Frobenius

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_395499.main) := by
  rintro ⟨c, hc⟩
  have h := (hc 2 1 (Equiv.swap 0 1)).1
  have htop : OMA.S_mo_395499.intrinsic ((1 : Equiv.Perm (Fin 2)).permMatrix ℝ)
      ((Equiv.swap (0 : Fin 2) 1).permMatrix ℝ) = ⊤ := by
    unfold OMA.S_mo_395499.intrinsic
    apply iInf_eq_top.2
    rintro ⟨f, hfc, hf0, hf1, horth⟩
    exfalso
    have hdc : ContinuousOn (fun t => (f t).det) (Set.Icc 0 1) :=
      (continuous_id.matrix_det).comp_continuousOn hfc
    have hsq : ∀ t ∈ Set.Icc (0 : ℝ) 1, (f t).det * (f t).det = 1 := by
      intro t ht
      have := congrArg Matrix.det (horth t ht)
      rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at this
      exact this
    have h0 : (f 0).det = 1 := by
      rw [hf0, Matrix.det_permutation]; simp
    have h1 : (f 1).det = -1 := by
      rw [hf1, Matrix.det_permutation, Equiv.Perm.sign_swap (by decide)]; simp
    have hmem : (0 : ℝ) ∈ Set.Icc ((f 1).det) ((f 0).det) := by
      rw [h0, h1]; constructor <;> norm_num
    obtain ⟨t, ht, ht0⟩ := intermediate_value_Icc' (zero_le_one) hdc hmem
    have := hsq t ht
    simp only at ht0
    rw [ht0] at this
    norm_num at this
  rw [htop] at h
  exact absurd h (by simp)

