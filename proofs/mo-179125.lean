import OMAStatements.S_mo_179125
import Mathlib

namespace OMA.S_mo_179125.Aux

open Polynomial in
theorem cp (a c b x y : ℝ) :
    (!![a, x, 0; x, c, y; 0, y, b] : Matrix (Fin 3) (Fin 3) ℝ).charpoly =
      X ^ 3 + C (-(a + c + b)) * X ^ 2 + C (a * c + a * b + c * b - x ^ 2 - y ^ 2) * X
        + C (-(a * c * b - a * y ^ 2 - b * x ^ 2)) := by
  unfold Matrix.charpoly
  rw [Matrix.det_fin_three]
  simp
  ring

open Polynomial in
theorem cubic_eq (α β γ α' β' γ' : ℝ) :
    (X ^ 3 + C α * X ^ 2 + C β * X + C γ : ℝ[X]) = X ^ 3 + C α' * X ^ 2 + C β' * X + C γ' ↔
      α = α' ∧ β = β' ∧ γ = γ' := by
  constructor
  · intro h
    have h0 := congrArg (fun p => Polynomial.coeff p 0) h
    have h1 := congrArg (fun p => Polynomial.coeff p 1) h
    have h2 := congrArg (fun p => Polynomial.coeff p 2) h
    simp [Polynomial.coeff_X, Polynomial.coeff_C, Polynomial.coeff_X_pow] at h0 h1 h2
    exact ⟨h2, h1, h0⟩
  · rintro ⟨rfl, rfl, rfl⟩; rfl

open Polynomial in
theorem target : ((X + 3) * (X - 1) * (X - 2) : ℝ[X]) =
    X ^ 3 + C (0 : ℝ) * X ^ 2 + C (-7 : ℝ) * X + C (6 : ℝ) := by
  simp only [map_neg, C_0, zero_mul, add_zero]
  have h7 : (C (7 : ℝ) : ℝ[X]) = 7 := map_ofNat C 7
  have h6 : (C (6 : ℝ) : ℝ[X]) = 6 := map_ofNat C 6
  rw [h7, h6]; ring

theorem p_nonneg {t : ℝ} (h : 0 ≤ (t + 3) * (t - 1) * (t - 2)) : (-3 ≤ t ∧ t ≤ 1) ∨ 2 ≤ t := by
  by_contra hc
  push Not at hc
  obtain ⟨h1, h2⟩ := hc
  rcases lt_or_ge t (-3) with h3 | h3
  · have := mul_pos (mul_pos_of_neg_of_neg (by linarith : t + 3 < 0) (by linarith : t - 1 < 0))
      (by linarith : 0 < 2 - t)
    nlinarith
  · have h4 := h1 h3
    have := mul_pos (mul_pos (by linarith : 0 < t + 3) (by linarith : 0 < t - 1))
      (by linarith : 0 < 2 - t)
    nlinarith

theorem p_nonpos {t : ℝ} (h : (t + 3) * (t - 1) * (t - 2) ≤ 0) : t ≤ -3 ∨ (1 ≤ t ∧ t ≤ 2) := by
  by_contra hc
  push Not at hc
  obtain ⟨h1, h2⟩ := hc
  rcases lt_or_ge t 1 with h3 | h3
  · have := mul_pos (mul_pos (by linarith : 0 < t + 3) (by linarith : 0 < 1 - t))
      (by linarith : 0 < 2 - t)
    nlinarith
  · have h4 := h2 h3
    have := mul_pos (mul_pos (by linarith : 0 < t + 3) (by linarith : 0 < t - 1))
      (by linarith : 0 < t - 2)
    nlinarith

theorem p_sign1 {t : ℝ} (h1 : -3 ≤ t) (h2 : t ≤ 1) : 0 ≤ (t + 3) * (t - 1) * (t - 2) := by
  have := mul_nonneg (mul_nonneg (by linarith : 0 ≤ t + 3) (by linarith : 0 ≤ 1 - t))
    (by linarith : 0 ≤ 2 - t)
  nlinarith

theorem p_sign2 {t : ℝ} (h1 : 1 ≤ t) (h2 : t ≤ 2) : (t + 3) * (t - 1) * (t - 2) ≤ 0 := by
  have := mul_nonneg (mul_nonneg (by linarith : 0 ≤ t + 3) (by linarith : 0 ≤ t - 1))
    (by linarith : 0 ≤ 2 - t)
  nlinarith

/-- existence of the off-diagonal entries when `a ≠ b` -/
theorem ex_xy (a b : ℝ) (hab : a ≠ b)
    (hu : 0 ≤ (a + 3) * (a - 1) * (a - 2) / (b - a))
    (hv : 0 ≤ (b + 3) * (b - 1) * (b - 2) / (a - b)) :
    ∃ x y : ℝ, 0 ≤ x ∧ 0 ≤ y ∧
      a * (-a - b) + a * b + (-a - b) * b - x ^ 2 - y ^ 2 = -7 ∧
      -(a * (-a - b) * b - a * y ^ 2 - b * x ^ 2) = 6 := by
  refine ⟨Real.sqrt ((a + 3) * (a - 1) * (a - 2) / (b - a)),
    Real.sqrt ((b + 3) * (b - 1) * (b - 2) / (a - b)), Real.sqrt_nonneg _, Real.sqrt_nonneg _, ?_⟩
  rw [Real.sq_sqrt hu, Real.sq_sqrt hv]
  have h1 : b - a ≠ 0 := sub_ne_zero.2 (Ne.symm hab)
  have h2 : a - b ≠ 0 := sub_ne_zero.2 hab
  constructor
  · field_simp
    ring
  · field_simp
    ring

end OMA.S_mo_179125.Aux

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_179125.main := by
  intro a c b
  simp only [OMA.S_mo_179125.Aux.cp, OMA.S_mo_179125.Aux.target, OMA.S_mo_179125.Aux.cubic_eq]
  constructor
  · rintro ⟨x, y, hx, hy, h2, h1, h0⟩
    have hc : c = -a - b := by linarith
    subst hc
    refine ⟨by ring, ?_⟩
    have ha : (b - a) * x ^ 2 = (a + 3) * (a - 1) * (a - 2) := by linear_combination h0 + a * h1
    have hb : (a - b) * y ^ 2 = (b + 3) * (b - 1) * (b - 2) := by linear_combination h0 + b * h1
    have hx2 := sq_nonneg x
    have hy2 := sq_nonneg y
    rcases lt_trichotomy a b with hab | hab | hab
    · have pa : 0 ≤ (a + 3) * (a - 1) * (a - 2) := by
        rw [← ha]; exact mul_nonneg (by linarith) hx2
      have pb : (b + 3) * (b - 1) * (b - 2) ≤ 0 := by
        rw [← hb]; exact mul_nonpos_of_nonpos_of_nonneg (by linarith) hy2
      rcases OMA.S_mo_179125.Aux.p_nonneg pa with ⟨h3, h4⟩ | h3 <;>
        rcases OMA.S_mo_179125.Aux.p_nonpos pb with h5 | ⟨h5, h6⟩
      · exact absurd h5 (by linarith)
      · exact Or.inl ⟨h3, h4, h5, h6⟩
      · exact absurd h5 (by linarith)
      · exact absurd h6 (by linarith)
    · subst hab
      have pa : (a + 3) * (a - 1) * (a - 2) = 0 := by rw [← ha]; ring
      have hs : 0 ≤ 7 - 3 * a ^ 2 := by nlinarith
      have h1a : a = 1 := by
        rcases mul_eq_zero.1 pa with h | h
        · rcases mul_eq_zero.1 h with h | h
          · exfalso; have : a = -3 := by linarith
            subst this; norm_num at hs
          · linarith
        · exfalso; have : a = 2 := by linarith
          subst this; norm_num at hs
      subst h1a
      exact Or.inl ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩
    · have pa : (a + 3) * (a - 1) * (a - 2) ≤ 0 := by
        rw [← ha]; exact mul_nonpos_of_nonpos_of_nonneg (by linarith) hx2
      have pb : 0 ≤ (b + 3) * (b - 1) * (b - 2) := by
        rw [← hb]; exact mul_nonneg (by linarith) hy2
      rcases OMA.S_mo_179125.Aux.p_nonneg pb with ⟨h3, h4⟩ | h3 <;>
        rcases OMA.S_mo_179125.Aux.p_nonpos pa with h5 | ⟨h5, h6⟩
      · exact absurd h5 (by linarith)
      · exact Or.inr ⟨h5, h6, h3, h4⟩
      · exact absurd h5 (by linarith)
      · exact absurd h6 (by linarith)
  · rintro ⟨hs, hbt⟩
    have hc : c = -a - b := by linarith
    subst hc
    by_cases hab : a = b
    · subst hab
      have h1a : a = 1 := by
        rcases hbt with ⟨_, h1, h2, _⟩ | ⟨h1, _, _, h2⟩ <;> linarith
      subst h1a
      exact ⟨2, 0, by norm_num, le_refl _, by norm_num, by norm_num, by norm_num⟩
    · have key : 0 ≤ (a + 3) * (a - 1) * (a - 2) / (b - a) ∧
          0 ≤ (b + 3) * (b - 1) * (b - 2) / (a - b) := by
        rcases hbt with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
        · have hlt : a < b := lt_of_le_of_ne (by linarith) hab
          exact ⟨div_nonneg (OMA.S_mo_179125.Aux.p_sign1 h1 h2) (by linarith),
            div_nonneg_of_nonpos (OMA.S_mo_179125.Aux.p_sign2 h3 h4) (by linarith)⟩
        · have hlt : b < a := lt_of_le_of_ne (by linarith) (Ne.symm hab)
          exact ⟨div_nonneg_of_nonpos (OMA.S_mo_179125.Aux.p_sign2 h1 h2) (by linarith),
            div_nonneg (OMA.S_mo_179125.Aux.p_sign1 h3 h4) (by linarith)⟩
      obtain ⟨x, y, hx, hy, h1, h0⟩ := OMA.S_mo_179125.Aux.ex_xy a b hab key.1 key.2
      exact ⟨x, y, hx, hy, by ring, h1, h0⟩
