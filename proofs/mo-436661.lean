import OMAStatements.S_mo_436661
import Mathlib

private lemma gammaR_ne_zero_of_ne_neg_nat {t : ℂ} (ht : ∀ m : ℕ, t / 2 ≠ -m) :
    Complex.Gammaℝ t ≠ 0 := by
  rw [Complex.Gammaℝ_def]
  apply mul_ne_zero
  · rw [Complex.cpow_ne_zero_iff]
    left
    exact Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  · exact Complex.Gamma_ne_zero ht

private lemma hasDerivAt_gammaR {t : ℂ} (ht : ∀ m : ℕ, t / 2 ≠ -m) :
    HasDerivAt Complex.Gammaℝ
      ((-Complex.log Real.pi / 2 + deriv Complex.Gamma (t / 2) / Complex.Gamma (t / 2) / 2) *
        Complex.Gammaℝ t) t := by
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have h1 : HasDerivAt (fun z : ℂ => (Real.pi : ℂ) ^ (-z / 2))
      ((Real.pi : ℂ) ^ (-t / 2) * Complex.log Real.pi * (-1 / 2)) t := by
    have hl : HasDerivAt (fun z : ℂ => -z / 2) (-1 / 2) t := by
      simpa using ((hasDerivAt_id t).neg.div_const 2)
    exact hl.const_cpow (Or.inl hpi)
  have h2 : HasDerivAt (fun z : ℂ => Complex.Gamma (z / 2))
      (deriv Complex.Gamma (t / 2) * (1 / 2)) t := by
    have hg : DifferentiableAt ℂ Complex.Gamma (t / 2) :=
      Complex.differentiableAt_Gamma _ ht
    have hd : HasDerivAt (fun z : ℂ => z / 2) (1 / 2) t := by
      simpa using ((hasDerivAt_id t).div_const 2)
    exact hg.hasDerivAt.comp t hd
  have hmul := h1.mul h2
  have hmul' := hmul.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z =>
    (Complex.Gammaℝ_def z).symm)
  have hgnz : Complex.Gamma (t / 2) ≠ 0 := Complex.Gamma_ne_zero ht
  exact hmul'.congr_deriv (by rw [Complex.Gammaℝ_def]; field_simp)

private lemma log_deriv_completedZeta {t : ℂ} (ht0 : t ≠ 0) (ht1 : t ≠ 1)
    (hzt : riemannZeta t ≠ 0) (hg : ∀ m : ℕ, t / 2 ≠ -m) :
    HasDerivAt completedRiemannZeta
      ((-Complex.log Real.pi / 2 + deriv Complex.Gamma (t / 2) / Complex.Gamma (t / 2) / 2 +
        deriv riemannZeta t / riemannZeta t) * completedRiemannZeta t) t := by
  have hG : Complex.Gammaℝ t ≠ 0 := gammaR_ne_zero_of_ne_neg_nat hg
  have hG_deriv := hasDerivAt_gammaR hg
  have hz_deriv : HasDerivAt riemannZeta (deriv riemannZeta t) t :=
    (differentiableAt_riemannZeta ht1).hasDerivAt
  have hmul := hG_deriv.mul hz_deriv
  have h_ev : (fun z => Complex.Gammaℝ z * riemannZeta z) =ᶠ[nhds t] completedRiemannZeta := by
    filter_upwards [(continuousAt_id (x := t)).eventually_ne ht0,
      hG_deriv.continuousAt.eventually_ne hG] with z hz hGz
    dsimp at hz
    rw [riemannZeta_def_of_ne_zero hz]
    field_simp
  refine (hmul.congr_of_eventuallyEq h_ev.symm).congr_deriv ?_
  have hct : completedRiemannZeta t ≠ 0 := by
    intro h
    apply hzt
    rw [riemannZeta_def_of_ne_zero ht0, h, zero_div]
  rw [riemannZeta_def_of_ne_zero ht0]
  field_simp

private lemma reflection_formula (s : ℂ) (hs0 : s ≠ 0) (hs1 : s ≠ 1)
    (hzs : riemannZeta s ≠ 0) (hg1 : ∀ m : ℕ, s / 2 ≠ -m)
    (hg2 : ∀ m : ℕ, (1 - s) / 2 ≠ -m) :
    deriv riemannZeta s / riemannZeta s + deriv riemannZeta (1 - s) / riemannZeta (1 - s) =
      Complex.log Real.pi -
        (deriv Complex.Gamma (s / 2) / Complex.Gamma (s / 2) +
          deriv Complex.Gamma ((1 - s) / 2) / Complex.Gamma ((1 - s) / 2)) / 2 := by
  have hs0' : 1 - s ≠ 0 := sub_ne_zero.mpr hs1.symm
  have hs1' : 1 - s ≠ 1 := by intro h; apply hs0; linear_combination -h
  have hGs : Complex.Gammaℝ s ≠ 0 := gammaR_ne_zero_of_ne_neg_nat hg1
  have hGs' : Complex.Gammaℝ (1 - s) ≠ 0 := gammaR_ne_zero_of_ne_neg_nat hg2
  have hcs : completedRiemannZeta s ≠ 0 := by
    intro h
    apply hzs
    rw [riemannZeta_def_of_ne_zero hs0, h, zero_div]
  have hzs' : riemannZeta (1 - s) ≠ 0 := by
    intro h
    apply hcs
    rw [← completedRiemannZeta_one_sub s]
    rw [riemannZeta_def_of_ne_zero hs0'] at h
    exact (div_eq_zero_iff.mp h).resolve_right hGs'
  have hA := log_deriv_completedZeta hs0 hs1 hzs hg1
  have hB := (log_deriv_completedZeta hs0' hs1' hzs' hg2).comp s ((hasDerivAt_id s).const_sub 1)
  have hB' := hB.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z =>
    (completedRiemannZeta_one_sub z).symm)
  have hC := hA.unique hB'
  rw [completedRiemannZeta_one_sub] at hC
  have hC' : (-Complex.log Real.pi / 2 + deriv Complex.Gamma (s / 2) / Complex.Gamma (s / 2) / 2 +
      deriv riemannZeta s / riemannZeta s) =
      -((-Complex.log Real.pi / 2 + deriv Complex.Gamma ((1 - s) / 2) / Complex.Gamma ((1 - s) / 2) / 2 +
      deriv riemannZeta (1 - s) / riemannZeta (1 - s))) := by
    apply mul_right_cancel₀ hcs
    linear_combination hC
  linear_combination hC'

private lemma half_sub_nat_ne_neg_nat (n m : ℕ) : (1 / 2 : ℂ) - (n : ℂ) ≠ -(m : ℂ) := by
  intro h
  have hre := congrArg Complex.re h
  simp only [Complex.sub_re, Complex.div_ofNat_re, Complex.one_re, Complex.natCast_re,
    Complex.neg_re] at hre
  have hZ : (1 : ℤ) - 2 * n = -2 * m := by
    have : ((1 : ℤ) - 2 * n : ℝ) = (-2 * m : ℝ) := by push_cast; linarith
    exact_mod_cast this
  omega

private lemma gamma_log_deriv_half_sub_nat (n : ℕ) :
    deriv Complex.Gamma (1 / 2 - (n : ℂ)) / Complex.Gamma (1 / 2 - (n : ℂ)) =
      -(Real.eulerMascheroniConstant : ℂ) - 2 * Complex.log 2 +
        2 * ∑ k ∈ Finset.range n, (1 : ℂ) / (2 * k + 1) := by
  induction n with
  | zero =>
    simp only [Nat.cast_zero, sub_zero, Finset.range_zero, Finset.sum_empty, mul_zero, add_zero]
    have hd : deriv Complex.Gamma (1 / 2) =
        -(Real.sqrt Real.pi : ℂ) * ((Real.eulerMascheroniConstant : ℂ) + 2 * Complex.log 2) := by
      have h := Complex.hasDerivAt_Gamma_one_half.deriv
      rw [h]
    have hg : Complex.Gamma (1 / 2) = (Real.sqrt Real.pi : ℂ) := by
      have h := Complex.Gamma_ofReal (1 / 2)
      rw [Real.Gamma_one_half_eq] at h
      simpa using h
    have hsqrt : (Real.sqrt Real.pi : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr Real.pi_pos)
    rw [hd, hg]
    field_simp
    ring
  | succ n ih =>
    set z : ℂ := 1 / 2 - ((n : ℂ) + 1)
    have hz : z ≠ 0 := by
      intro h
      have hre := congrArg Complex.re h
      simp only [z, Complex.sub_re, Complex.div_ofNat_re, Complex.one_re, Complex.add_re,
        Complex.natCast_re, Complex.zero_re] at hre
      have hZ : (1 : ℤ) - 2 * (n + 1) = 0 := by
        have : ((1 : ℤ) - 2 * (n + 1) : ℝ) = 0 := by linarith
        exact_mod_cast this
      omega
    have hzp1 : z + 1 = 1 / 2 - (n : ℂ) := by
      simp only [z]
      ring
    have hz_nat : ∀ m : ℕ, z ≠ -(m : ℂ) := by
      intro m
      simpa [z, Nat.cast_add, Nat.cast_one] using half_sub_nat_ne_neg_nat (n + 1) m
    have hGz : Complex.Gamma z ≠ 0 := Complex.Gamma_ne_zero hz_nat
    have hGz1 : Complex.Gamma (z + 1) ≠ 0 := by
      rw [Complex.Gamma_add_one z hz]
      exact mul_ne_zero hz hGz
    have hderiv := Complex.deriv_Gamma_add_one z hz
    have hval := Complex.Gamma_add_one z hz
    have hrel : deriv Complex.Gamma z / Complex.Gamma z =
        deriv Complex.Gamma (z + 1) / Complex.Gamma (z + 1) - 1 / z := by
      rw [hderiv, hval]
      field_simp
      ring
    rw [hzp1, ih] at hrel
    rw [show (1 / 2 - ((n + 1 : ℕ) : ℂ)) = z by simp only [z, Nat.cast_add, Nat.cast_one]]
    rw [hrel, Finset.sum_range_succ]
    have hinv : -(1 / z) = 2 / (2 * (n : ℂ) + 1) := by
      have hne : 2 * (n : ℂ) + 1 ≠ 0 := by
        intro h
        have hre := congrArg Complex.re h
        simp only [Complex.add_re, Complex.mul_re, Complex.re_ofNat, Complex.natCast_re,
          Complex.im_ofNat, Complex.natCast_im, mul_zero, sub_zero, Complex.one_re,
          Complex.zero_re] at hre
        linarith
      have hz_eq : z = -(2 * (n : ℂ) + 1) / 2 := by simp only [z]; ring
      rw [hz_eq]
      field_simp
    calc -(Real.eulerMascheroniConstant : ℂ) - 2 * Complex.log 2 +
          2 * ∑ k ∈ Finset.range n, (1 : ℂ) / (2 * k + 1) - 1 / z
        = -(Real.eulerMascheroniConstant : ℂ) - 2 * Complex.log 2 +
          2 * ∑ k ∈ Finset.range n, (1 : ℂ) / (2 * k + 1) + -(1 / z) := by ring
      _ = -(Real.eulerMascheroniConstant : ℂ) - 2 * Complex.log 2 +
          2 * ∑ k ∈ Finset.range n, (1 : ℂ) / (2 * k + 1) + 2 / (2 * (n : ℂ) + 1) := by rw [hinv]
      _ = -(Real.eulerMascheroniConstant : ℂ) - 2 * Complex.log 2 +
          2 * (∑ k ∈ Finset.range n, (1 : ℂ) / (2 * k + 1) + 1 / (2 * (n : ℂ) + 1)) := by ring

private lemma zeta_log_deriv_zero :
    deriv riemannZeta 0 / riemannZeta 0 = Complex.log (2 * Real.pi) := by
  rw [deriv_riemannZeta_zero, riemannZeta_zero]
  ring

private lemma main_nat (n : ℕ) :
    (Real.eulerMascheroniConstant : ℂ) =
      (harmonic n : ℂ) / 2 + (∑ k ∈ Finset.range (n + 1), (1 : ℂ) / (2 * k + 1)) +
        deriv riemannZeta (2 * (n + 1)) / riemannZeta (2 * (n + 1)) -
        deriv riemannZeta 0 / riemannZeta 0 +
        deriv riemannZeta (1 - 2 * (n + 1)) / riemannZeta (1 - 2 * (n + 1)) := by
  set s : ℂ := 2 * ((n : ℂ) + 1)
  have hs_re : 1 < s.re := by
    simp only [s, Complex.mul_re, Complex.re_ofNat, Complex.add_re, Complex.natCast_re,
      Complex.one_re, Complex.im_ofNat, Complex.add_im, Complex.natCast_im, Complex.one_im,
      add_zero, mul_zero, sub_zero]
    linarith
  have hs0 : s ≠ 0 := by
    intro h
    rw [h] at hs_re
    simp only [Complex.zero_re] at hs_re
    linarith
  have hs1 : s ≠ 1 := by
    intro h
    rw [h] at hs_re
    simp at hs_re
  have hzs : riemannZeta s ≠ 0 := riemannZeta_ne_zero_of_one_lt_re hs_re
  have hg1 : ∀ m : ℕ, s / 2 ≠ -(m : ℂ) := by
    intro m h
    have hre := congrArg Complex.re h
    simp only [s, mul_div_cancel_left₀ _ (two_ne_zero' ℂ), Complex.add_re, Complex.natCast_re,
      Complex.one_re, Complex.neg_re] at hre
    linarith
  have hg2 : ∀ m : ℕ, (1 - s) / 2 ≠ -(m : ℂ) := by
    intro m h
    have hEq : (1 - s) / 2 = 1 / 2 - ((n : ℂ) + 1) := by
      simp only [s]
      ring
    rw [hEq] at h
    exact half_sub_nat_ne_neg_nat (n + 1) m (by simpa [Nat.cast_add, Nat.cast_one] using h)
  have hrefl := reflection_formula s hs0 hs1 hzs hg1 hg2
  have hs_half : s / 2 = (n : ℂ) + 1 := by simp only [s]; ring
  have h1s_half : (1 - s) / 2 = 1 / 2 - ((n + 1 : ℕ) : ℂ) := by
    simp only [s, Nat.cast_add, Nat.cast_one]
    ring
  have hG1 : deriv Complex.Gamma (s / 2) / Complex.Gamma (s / 2) =
      -(Real.eulerMascheroniConstant : ℂ) + (harmonic n : ℂ) := by
    rw [hs_half, Complex.deriv_Gamma_nat n, Complex.Gamma_nat_eq_factorial n]
    have hfac : ((Nat.factorial n : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    field_simp
  have hG2 : deriv Complex.Gamma ((1 - s) / 2) / Complex.Gamma ((1 - s) / 2) =
      -(Real.eulerMascheroniConstant : ℂ) - 2 * Complex.log 2 +
        2 * ∑ k ∈ Finset.range (n + 1), (1 : ℂ) / (2 * k + 1) := by
    rw [h1s_half]
    exact gamma_log_deriv_half_sub_nat (n + 1)
  have hlog : Complex.log Real.pi + Complex.log 2 = Complex.log (2 * Real.pi) := by
    have hpi_pos : (0 : ℝ) < Real.pi := Real.pi_pos
    have h2_pos : (0 : ℝ) < 2 := by norm_num
    rw [← Complex.ofReal_log hpi_pos.le,
      show Complex.log (2 : ℂ) = ((Real.log 2 : ℝ) : ℂ) from
        (Complex.ofReal_log h2_pos.le).symm]
    rw [← Complex.ofReal_add,
      show (2 : ℂ) * Real.pi = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_log (mul_pos h2_pos hpi_pos).le,
      Real.log_mul h2_pos.ne' hpi_pos.ne', add_comm]
  rw [hG1, hG2] at hrefl
  rw [zeta_log_deriv_zero]
  change (Real.eulerMascheroniConstant : ℂ) =
    (harmonic n : ℂ) / 2 + (∑ k ∈ Finset.range (n + 1), (1 : ℂ) / (2 * k + 1)) +
      deriv riemannZeta s / riemannZeta s - Complex.log (2 * Real.pi) +
      deriv riemannZeta (1 - s) / riemannZeta (1 - s)
  linear_combination -hrefl - hlog

theorem OMA.solution : type_of% @OMA.S_mo_436661.main := by
  refine ⟨?_, main_nat, reflection_formula⟩
  have h0 := main_nat 0
  simp only [harmonic_zero, Rat.cast_zero, zero_div, zero_add, Finset.range_one,
    Finset.sum_singleton, Nat.cast_zero, mul_zero, div_one] at h0
  convert h0 using 2 <;> ring_nf
