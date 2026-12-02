import OMAStatements.S_mo_366542
import Mathlib

open scoped ComplexConjugate in
theorem OMA.solution : type_of% @OMA.S_mo_366542.main := by
  intro 𝕜 _ E _ _ _ x y hy
  intro gap
  have hy2 : (0:ℝ) < ‖y‖ ^ 2 := by positivity
  have key : ‖(inner 𝕜 y x) • y - (inner 𝕜 y y) • x‖ ^ 2
      = ‖y‖ ^ 2 * (‖y‖ ^ 2 * ‖x‖ ^ 2 - ‖inner 𝕜 y x‖ ^ 2) := by
    rw [@norm_sub_sq 𝕜, norm_smul, norm_smul, inner_smul_left, inner_smul_right,
      inner_self_eq_norm_sq_to_K]
    rw [show (starRingEnd 𝕜) (inner 𝕜 y x) * ((‖y‖:𝕜) ^ 2 * inner 𝕜 y x)
      = ((‖y‖ ^ 2 * ‖inner 𝕜 y x‖ ^ 2 : ℝ) : 𝕜) by
        rw [mul_left_comm, RCLike.conj_mul]; push_cast; ring]
    rw [RCLike.ofReal_re, norm_pow, RCLike.norm_ofReal, abs_norm]
    ring
  have hgap : gap = ‖y‖ ^ 2 * ‖x‖ ^ 2 - ‖inner 𝕜 y x‖ ^ 2 := by
    show ‖(inner 𝕜 y x) • y - (inner 𝕜 y y) • x‖ ^ 2 / ‖y‖ ^ 2 = _
    rw [key]; field_simp
  refine ⟨by rw [hgap]; ring, by show 0 ≤ _ / _; positivity, ?_⟩
  constructor
  · rintro h ⟨c, hc⟩
    have : (inner 𝕜 y x) • y - (inner 𝕜 y y) • x = 0 := by
      rw [hc, inner_smul_right, smul_smul, mul_comm, sub_self]
    have : gap = 0 := by show _ / _ = _; rw [this]; simp
    linarith
  · intro h
    rcases (show (0:ℝ) ≤ gap by show 0 ≤ _ / _; positivity).lt_or_eq with h1 | h1
    · exact h1
    · exfalso; apply h
      have h0 : ‖(inner 𝕜 y x) • y - (inner 𝕜 y y) • x‖ ^ 2 = 0 := by
        have := h1.symm; change _ / _ = _ at this
        rcases div_eq_zero_iff.mp this with h2 | h2
        · exact h2
        · exact absurd h2 hy2.ne'
      have h3 : (inner 𝕜 y x) • y = (inner 𝕜 y y) • x := by
        rw [← sub_eq_zero, ← norm_eq_zero]; exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h0
      have hb : (inner 𝕜 y y) ≠ 0 := inner_self_ne_zero.mpr hy
      refine ⟨(inner 𝕜 y y)⁻¹ * inner 𝕜 y x, ?_⟩
      rw [mul_smul, h3, smul_smul, inv_mul_cancel₀ hb, one_smul]
