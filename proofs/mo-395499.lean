import OMAStatements.S_mo_395499
import Mathlib

open OMA.S_mo_395499

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_395499.main) := by
  rintro ⟨c, hc⟩
  let p : Equiv.Perm (Fin 2) := 1
  let q := Equiv.swap (0 : Fin 2) 1
  have h := (hc 2 (by decide) p q).1
  have hdist : riem (p.permMatrix ℝ) (q.permMatrix ℝ) = ⊤ := by
    unfold riem
    apply top_unique
    apply le_sInf
    rintro r ⟨f, hf, h0, h1, hort, _⟩
    have hd : Continuous (fun t => (f t).det) := by fun_prop
    have hz : (0 : ℝ) ∈ Set.Icc (f 1).det (f 0).det := by
      rw [h0, h1, Matrix.det_permutation, Matrix.det_permutation]
      norm_num [p, q, Equiv.Perm.sign_swap]
    obtain ⟨t, ht⟩ := intermediate_value_univ (1 : unitInterval) 0 hd hz
    have hh := congrArg Matrix.det (hort t)
    simp only [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at hh
    change (f t).det = 0 at ht
    rw [ht] at hh
    norm_num at hh
  rw [hdist] at h
  simpa using h
