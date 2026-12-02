import OMAStatements.S_mo_103974
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_103974.main := by
  intro a b c k hk habc x hx
  by_contra hre0
  have hre : 0 ≤ x.re := not_lt.mp hre0
  have h1 : ‖Complex.exp (-x)‖ ≤ 1 := by
    rw [Complex.norm_exp]; simp; linarith
  have h2 : ‖Complex.exp (-((k : ℂ) * x))‖ ≤ 1 := by
    rw [Complex.norm_exp]
    simp only [Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero]
    rw [Real.exp_le_one_iff]; nlinarith
  have hy : x + a = -(b * Complex.exp (-x) + c * Complex.exp (-((k : ℂ) * x))) := by
    linear_combination hx
  have hn : ‖x + a‖ ≤ ‖b‖ + ‖c‖ := by
    rw [hy, norm_neg]
    calc ‖b * Complex.exp (-x) + c * Complex.exp (-((k : ℂ) * x))‖
        ≤ ‖b * Complex.exp (-x)‖ + ‖c * Complex.exp (-((k : ℂ) * x))‖ := norm_add_le _ _
      _ ≤ ‖b‖ + ‖c‖ := by
        rw [norm_mul, norm_mul]
        gcongr
        · nlinarith [norm_nonneg b]
        · nlinarith [norm_nonneg c]
  have hre2 : (x + a).re ≤ ‖x + a‖ := Complex.re_le_norm _
  simp at hre2
  linarith

