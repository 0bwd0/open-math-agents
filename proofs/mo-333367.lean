import OMAStatements.S_mo_333367
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_333367.main) := by
  rintro ⟨c, hc, h⟩
  have h1 := h 1 Nat.one_pos (fun _ => 1) (fun _ => Or.inl rfl)
  have htrig : ∀ θ : ℝ, OMA.S_mo_333367.trig 1 (fun _ => 1) θ = 1 := by
    intro θ
    unfold OMA.S_mo_333367.trig
    simp [Fin.sum_univ_one]
  have hnorm : OMA.S_mo_333367.l4norm 1 (fun _ => 1) = 1 := by
    unfold OMA.S_mo_333367.l4norm
    simp only [htrig, norm_one, one_pow, intervalIntegral.integral_const, sub_zero, smul_eq_mul,
      mul_one]
    have hpi : (2 * Real.pi : ℝ) ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
    rw [div_self hpi, Real.one_rpow]
  rw [hnorm] at h1
  exact lt_asymm (lt_add_of_pos_right (1 : ℝ) hc) h1
