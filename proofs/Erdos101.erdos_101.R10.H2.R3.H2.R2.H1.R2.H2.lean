import OMAReductions.R_Erdos101_erdos_101_R10_H2_R3_H2_R2_H1_R2
-- Credit: @Oceanswave

/-!
Eliminating the offset between two distinct points on the punctured unit sphere shows that both
unit normals `(n 0, n 1)` and `(m 0, m 1)` are orthogonal to the nonzero stereographic difference
vector `(dx, dy)`, forcing `(n 0, n 1) = ±(m 0, m 1)`. Sign normalization eliminates the minus
sign, and the incidence equation at `u` then forces `n 2 = m 2`.
-/

theorem OMA.solution :
    OMA.R_Erdos101_erdos_101_R10_H2_R3_H2_R2_H1_R2.H2 := by
  dsimp only [OMA.R_Erdos101_erdos_101_R10_H2_R3_H2_R2_H1_R2.H2]
  intro U C hU hC n hn m hm u hu v hv huv hnu hnv hmu hmv
  obtain ⟨hu_sq, hu_lt⟩ := hU u hu
  obtain ⟨hv_sq, hv_lt⟩ := hU v hv
  obtain ⟨hn_sq, hn_pos⟩ := hC n hn
  obtain ⟨hm_sq, hm_pos⟩ := hC m hm
  have hu1 : 1 - u 2 ≠ 0 := by linarith
  have hv1 : 1 - v 2 ≠ 0 := by linarith
  let dx : ℝ := u 0 * (1 - v 2) - v 0 * (1 - u 2)
  let dy : ℝ := u 1 * (1 - v 2) - v 1 * (1 - u 2)
  have hd_ne : dx ≠ 0 ∨ dy ≠ 0 := by
    by_contra h0
    have hx : u 0 * (1 - v 2) = v 0 * (1 - u 2) :=
      sub_eq_zero.mp (Classical.byContradiction fun hne => h0 (Or.inl hne))
    have hy : u 1 * (1 - v 2) = v 1 * (1 - u 2) :=
      sub_eq_zero.mp (Classical.byContradiction fun hne => h0 (Or.inr hne))
    have hsq : (u 0 ^ 2 + u 1 ^ 2) * (1 - v 2) ^ 2 = (v 0 ^ 2 + v 1 ^ 2) * (1 - u 2) ^ 2 := by
      linear_combination (u 0 * (1 - v 2) + v 0 * (1 - u 2)) * hx +
        (u 1 * (1 - v 2) + v 1 * (1 - u 2)) * hy
    have h2 : 2 * (1 - u 2) * (1 - v 2) * (u 2 - v 2) = 0 := by
      linear_combination hsq - (1 - v 2) ^ 2 * hu_sq + (1 - u 2) ^ 2 * hv_sq
    have h2_ne : 2 * (1 - u 2) * (1 - v 2) ≠ 0 := by nlinarith
    have hu2 : u 2 = v 2 := sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left h2_ne)
    rw [hu2] at hx hy
    have hu0 : u 0 = v 0 := mul_right_cancel₀ hv1 hx
    have hu1' : u 1 = v 1 := mul_right_cancel₀ hv1 hy
    apply huv
    funext i
    fin_cases i
    · exact hu0
    · exact hu1'
    · exact hu2
  have hnd : n 0 * dx + n 1 * dy = 0 := by
    dsimp only [dx, dy]
    linear_combination (1 - v 2) * hnu - (1 - u 2) * hnv
  have hmd : m 0 * dx + m 1 * dy = 0 := by
    dsimp only [dx, dy]
    linear_combination (1 - v 2) * hmu - (1 - u 2) * hmv
  have hdet : n 0 * m 1 - n 1 * m 0 = 0 := by
    rcases hd_ne with hdx | hdy
    · have h : (n 0 * m 1 - n 1 * m 0) * dx = 0 := by linear_combination m 1 * hnd - n 1 * hmd
      exact (mul_eq_zero.mp h).resolve_right hdx
    · have h : (n 0 * m 1 - n 1 * m 0) * dy = 0 := by linear_combination n 0 * hmd - m 0 * hnd
      exact (mul_eq_zero.mp h).resolve_right hdy
  have hnm01 : n 0 = m 0 ∧ n 1 = m 1 := by
    set a0 : ℝ := n 0
    set a1 : ℝ := n 1
    set b0 : ℝ := m 0
    set b1 : ℝ := m 1
    have ha : a0 ^ 2 + a1 ^ 2 = 1 := hn_sq
    have hb : b0 ^ 2 + b1 ^ 2 = 1 := hm_sq
    have hd : a0 * b1 - a1 * b0 = 0 := hdet
    have hlag : (a0 * b0 + a1 * b1) ^ 2 = 1 := by
      calc (a0 * b0 + a1 * b1) ^ 2
          = (a0 ^ 2 + a1 ^ 2) * (b0 ^ 2 + b1 ^ 2) - (a0 * b1 - a1 * b0) ^ 2 := by ring
        _ = 1 * 1 - 0 ^ 2 := by rw [ha, hb, hd]
        _ = 1 := by norm_num
    have hpm : (a0 * b0 + a1 * b1 - 1) * (a0 * b0 + a1 * b1 + 1) = 0 := by
      have : (a0 * b0 + a1 * b1 - 1) * (a0 * b0 + a1 * b1 + 1) = (a0 * b0 + a1 * b1) ^ 2 - 1 := by ring
      rw [this, hlag, sub_self]
    rcases mul_eq_zero.mp hpm with hplus | hminus
    · have hdot : a0 * b0 + a1 * b1 = 1 := sub_eq_zero.mp hplus
      have h01 : (a0 - b0) ^ 2 + (a1 - b1) ^ 2 = 0 := by
        calc (a0 - b0) ^ 2 + (a1 - b1) ^ 2
            = (a0 ^ 2 + a1 ^ 2) + (b0 ^ 2 + b1 ^ 2) - 2 * (a0 * b0 + a1 * b1) := by ring
          _ = 1 + 1 - 2 * 1 := by rw [ha, hb, hdot]
          _ = 0 := by norm_num
      have hs0 : (a0 - b0) ^ 2 = 0 := by linarith [sq_nonneg (a0 - b0), sq_nonneg (a1 - b1)]
      have hs1 : (a1 - b1) ^ 2 = 0 := by linarith [sq_nonneg (a0 - b0), sq_nonneg (a1 - b1)]
      exact ⟨sub_eq_zero.mp (sq_eq_zero_iff.mp hs0), sub_eq_zero.mp (sq_eq_zero_iff.mp hs1)⟩
    · have hdot : a0 * b0 + a1 * b1 = -1 := by linarith
      have h01 : (a0 + b0) ^ 2 + (a1 + b1) ^ 2 = 0 := by
        calc (a0 + b0) ^ 2 + (a1 + b1) ^ 2
            = (a0 ^ 2 + a1 ^ 2) + (b0 ^ 2 + b1 ^ 2) + 2 * (a0 * b0 + a1 * b1) := by ring
          _ = 1 + 1 + 2 * (-1) := by rw [ha, hb, hdot]
          _ = 0 := by norm_num
      have hs0 : (a0 + b0) ^ 2 = 0 := by linarith [sq_nonneg (a0 + b0), sq_nonneg (a1 + b1)]
      have hs1 : (a1 + b1) ^ 2 = 0 := by linarith [sq_nonneg (a0 + b0), sq_nonneg (a1 + b1)]
      have hn0 : a0 + b0 = 0 := sq_eq_zero_iff.mp hs0
      have hn1 : a1 + b1 = 0 := sq_eq_zero_iff.mp hs1
      exfalso
      rcases hn_pos with h1 | ⟨h1, h2⟩ <;> rcases hm_pos with h3 | ⟨h3, h4⟩ <;> linarith
  have hn2 : n 2 = m 2 := by
    have h : (n 2 - m 2) * (1 - u 2) = 0 := by
      linear_combination hnu - hmu - u 0 * hnm01.1 - u 1 * hnm01.2
    exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right hu1)
  funext i
  fin_cases i
  · exact hnm01.1
  · exact hnm01.2
  · exact hn2
