import OMAReductions.R_Mathoverflow17560_mathoverflow_17560_R1_H2_R1
import Mathlib

/-! `1, x` are `ℚ`-independent for irrational `x` (a relation `s + t x = 0` with `t ≠ 0` makes
`x` rational), and `log 2, log 3` are `ℚ`-independent: clearing denominators gives integers with
`A log 2 + B log 3 = 0`, hence `2 ^ a = 3 ^ b` in `ℕ`, which forces `a = b = 0` by parity. -/

namespace OMA.Step_Mathoverflow17560_H2_R1_H2

theorem nat_case (a b : ℕ) (h : (a : ℝ) * Real.log 2 = b * Real.log 3) : a = 0 ∧ b = 0 := by
  have h2 : (((2 : ℕ) ^ a : ℕ) : ℝ) = (((3 : ℕ) ^ b : ℕ) : ℝ) := by
    have e : Real.log ((2 : ℝ) ^ a) = Real.log ((3 : ℝ) ^ b) := by
      rw [Real.log_pow, Real.log_pow]; exact h
    have := Real.log_injOn_pos (Set.mem_Ioi.2 (by positivity)) (Set.mem_Ioi.2 (by positivity)) e
    push_cast
    exact this
  have h3 : 2 ^ a = 3 ^ b := by exact_mod_cast h2
  have ha : a = 0 := by
    by_contra hne
    have h4 : 2 ∣ 3 ^ b := h3 ▸ dvd_pow_self 2 hne
    have : 2 ∣ 3 := Nat.Prime.dvd_of_dvd_pow Nat.prime_two h4
    omega
  subst ha
  refine ⟨rfl, ?_⟩
  by_contra hb
  have := Nat.one_lt_pow hb (by norm_num : 1 < 3)
  rw [pow_zero] at h3
  omega

theorem int_nonneg (A B : ℤ) (hA : 0 ≤ A) (h : (A : ℝ) * Real.log 2 + B * Real.log 3 = 0) :
    A = 0 ∧ B = 0 := by
  have l2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have l3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hB : B ≤ 0 := by
    by_contra hB
    have h1 : (1 : ℝ) ≤ B := by exact_mod_cast (by omega : (1 : ℤ) ≤ B)
    have h0 : (0 : ℝ) ≤ A := by exact_mod_cast hA
    nlinarith
  obtain ⟨a, rfl⟩ := Int.eq_ofNat_of_zero_le hA
  obtain ⟨b, hb⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ -B)
  have hB' : B = -(b : ℤ) := by omega
  subst hB'
  have := nat_case a b (by push_cast at h; linarith)
  omega

theorem int_case (A B : ℤ) (h : (A : ℝ) * Real.log 2 + B * Real.log 3 = 0) :
    A = 0 ∧ B = 0 := by
  rcases le_total 0 A with hA | hA
  · exact int_nonneg A B hA h
  · have := int_nonneg (-A) (-B) (by omega) (by push_cast; linarith)
    omega

theorem logs_indep :
    LinearIndependent ℚ ![(Real.log 2 : ℂ), (Real.log 3 : ℂ)] := by
  rw [LinearIndependent.pair_iff]
  intro s t h
  rw [Rat.smul_def, Rat.smul_def] at h
  have hr := congrArg Complex.re h
  simp only [Complex.add_re, Complex.mul_re, Complex.ratCast_re, Complex.ratCast_im,
    Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, Complex.zero_re] at hr
  have hs : (s : ℝ) = s.num / s.den := Rat.cast_def s
  have ht : (t : ℝ) = t.num / t.den := Rat.cast_def t
  have sd : (0 : ℝ) < s.den := by exact_mod_cast s.pos
  have td : (0 : ℝ) < t.den := by exact_mod_cast t.pos
  have key : ((s.num * t.den : ℤ) : ℝ) * Real.log 2 + ((t.num * s.den : ℤ) : ℝ) * Real.log 3 = 0 := by
    rw [hs, ht] at hr
    push_cast
    field_simp at hr
    linear_combination hr
  obtain ⟨h1, h2⟩ := int_case _ _ key
  have tden : (t.den : ℤ) ≠ 0 := by exact_mod_cast t.pos.ne'
  have sden : (s.den : ℤ) ≠ 0 := by exact_mod_cast s.pos.ne'
  have hs0 : s.num = 0 := by
    rcases mul_eq_zero.1 h1 with h | h
    · exact h
    · exact absurd h tden
  have ht0 : t.num = 0 := by
    rcases mul_eq_zero.1 h2 with h | h
    · exact h
    · exact absurd h sden
  exact ⟨Rat.num_eq_zero.1 hs0, Rat.num_eq_zero.1 ht0⟩

theorem one_x_indep (x : ℝ) (hx : Irrational x) : LinearIndependent ℚ ![1, (x : ℂ)] := by
  rw [LinearIndependent.pair_iff]
  intro s t h
  rw [Rat.smul_def, Rat.smul_def] at h
  have hr := congrArg Complex.re h
  simp at hr
  by_cases ht : t = 0
  · subst ht
    simp at hr
    exact ⟨hr, rfl⟩
  · exfalso
    have htr : (t : ℝ) ≠ 0 := by exact_mod_cast ht
    apply hx.ne_rat (-s / t)
    push_cast
    field_simp
    linarith

end OMA.Step_Mathoverflow17560_H2_R1_H2

theorem OMA.solution : OMA.R_Mathoverflow17560_mathoverflow_17560_R1_H2_R1.H2 :=
  fun x hx => ⟨OMA.Step_Mathoverflow17560_H2_R1_H2.one_x_indep x hx,
    OMA.Step_Mathoverflow17560_H2_R1_H2.logs_indep⟩
