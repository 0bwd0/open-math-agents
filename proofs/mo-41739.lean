import OMAStatements.S_mo_41739
import Mathlib

open OMA.S_mo_41739

private theorem hopfDot (a b c d : ℂ) :
    dot (spherePt a b) (spherePt c d) = 2 * ‖starRingEnd ℂ a * c + starRingEnd ℂ b * d‖^2 - (‖a‖^2 + ‖b‖^2)*(‖c‖^2 + ‖d‖^2) := by
  simp only [dot, spherePt, Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]
  ring

private theorem lagrange (a b c d : ℂ) : ‖starRingEnd ℂ a * c + starRingEnd ℂ b * d‖^2 + ‖a*d-b*c‖^2 = (‖a‖^2 + ‖b‖^2)*(‖c‖^2 + ‖d‖^2) := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]
  ring

theorem OMA.solution : type_of% @OMA.S_mo_41739.main := by
  intro a b c d h k
  constructor
  · have e := lagrange a b a b
    rw [mul_comm b a, sub_self, norm_zero, h] at e
    rw [hopfDot, h]
    linarith
  · let t := ‖starRingEnd ℂ a * c + starRingEnd ℂ b * d‖
    have ht : 0 ≤ t := norm_nonneg _
    have e := lagrange a b c d
    rw [h, k] at e
    have ht' : t ≤ 1 := by dsimp [t]; nlinarith [sq_nonneg ‖a*d-b*c‖, sq_nonneg (t-1)]
    have he : dot (spherePt a b) (spherePt c d) = Real.cos (2 * Real.arccos t) := by
      rw [hopfDot, h, k, Real.cos_two_mul, Real.cos_arccos (by linarith : -1 ≤ t) ht']
      ring
    rw [he, Real.arccos_cos (by linarith [Real.arccos_nonneg t]) (by linarith [Real.arccos_le_pi_div_two.mpr ht])]
