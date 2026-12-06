import OMAStatements.S_mo_293498
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_293498.main) := by
  intro H
  obtain ⟨h, e⟩ := H ⟨!![1, 1; 0, 1], by simp [Matrix.det_fin_two]⟩ 2 one_le_two
  have := congrArg (fun x : Matrix.SpecialLinearGroup (Fin 2) ℤ => (x : Matrix (Fin 2) (Fin 2) ℤ)) e
  simp [pow_two, ← Matrix.ext_iff, Fin.forall_fin_two, Matrix.mul_apply] at this
  obtain ⟨⟨a, b⟩, c, d⟩ := this
  rcases Int.eq_one_or_neg_one_of_mul_eq_one' (show h.1 0 1 * (h.1 0 0 + h.1 1 1) = 1 by linear_combination b) with ⟨-, k⟩ | ⟨-, k⟩ <;> have z : h.1 1 0 = 0 := (by nlinarith) <;> simp only [z, mul_zero, zero_mul, add_zero] at a d <;> have := congrArg (· ^ 2) k <;> ring_nf at this a d <;> omega
