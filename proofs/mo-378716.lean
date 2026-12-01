import OMAStatements.S_mo_378716
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_378716.main := by
  intro V _ _ L Λ D B Da Ba Θ n k η hL hD hB hc hΘ hK hb hba hg
  have h := hK η
  rw [hb, map_zero, zero_sub, neg_smul, neg_inj] at h
  have he := (hL (Λ η) η).symm
  rw [hc, inner_smul_right, hΘ, inner_add_right, hB, hba, inner_zero_left,
    add_zero, hD, h, inner_smul_right] at he
  have he' : (2 * (Real.pi : ℂ)) * inner ℂ (Λ η) (Λ η) = -inner ℂ (Da η) (Da η) := by
    rw [he]
    have hp : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    field_simp
    ring_nf
    simp [Complex.I_sq]
  simp only [inner_self_eq_norm_sq_to_K] at he'
  have hr : (2 * Real.pi) * ‖Λ η‖ ^ 2 = - ‖Da η‖ ^ 2 := by
    apply Complex.ofReal_inj.mp
    push_cast
    exact he'
  have hp := Real.pi_pos
  have hz : ‖Λ η‖ = 0 := by
    by_contra hh
    have : 0 < (2 * Real.pi) * ‖Λ η‖ ^ 2 := by positivity
    nlinarith [sq_nonneg ‖Da η‖]
  have hd : ‖Da η‖ = 0 := by rw [hz] at hr; nlinarith
  have hl := norm_eq_zero.mp hz
  refine ⟨hl, norm_eq_zero.mp hd, ?_⟩
  intro hk
  have ha := congrArg (fun v => inner ℂ η v) hg
  simp only [hl, map_zero, zero_sub, inner_neg_right, inner_smul_right] at ha
  have ht := congrArg (starRingEnd ℂ) (hL η (L η))
  simp only [inner_conj_symm] at ht
  rw [← ht] at ha
  simp only [inner_self_eq_norm_sq_to_K] at ha
  have hr' : - ‖L η‖ ^ 2 = ((k : ℝ) - n) * ‖η‖ ^ 2 := by
    apply Complex.ofReal_inj.mp
    push_cast
    exact ha
  apply norm_eq_zero.mp
  by_contra hh
  have hkn : (n : ℝ) < k := by exact_mod_cast hk
  have : 0 < ((k : ℝ) - n) * ‖η‖ ^ 2 := by positivity
  nlinarith [sq_nonneg ‖L η‖]
