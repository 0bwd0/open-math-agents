import OMAStatements.S_mo_407264
import Mathlib

open OMA.S_mo_407264

private lemma one_le_arg_g (z : ℂ) : 1 ≤ (‖z‖ + ‖z - 4‖) / 4 := by
  have h : (4 : ℝ) ≤ ‖z‖ + ‖z - 4‖ := by
    calc (4 : ℝ) = ‖(4 : ℂ)‖ := by norm_num
      _ = ‖z - (z - 4)‖ := by ring_nf
      _ ≤ ‖z‖ + ‖z - 4‖ := norm_sub_le z (z - 4)
  linarith

private lemma g_nonneg (z : ℂ) : 0 ≤ g z :=
  Real.arcosh_nonneg (one_le_arg_g z)

private lemma continuous_g : Continuous g := by
  unfold g
  refine Real.continuousOn_arcosh.comp_continuous ?_ (fun z => one_le_arg_g z)
  fun_prop

private lemma g_eq_zero_iff (z : ℂ) :
    g z = 0 ↔ z.im = 0 ∧ 0 ≤ z.re ∧ z.re ≤ 4 := by
  unfold g
  rw [Real.arcosh_eq_zero_iff (one_le_arg_g z)]
  constructor
  · intro h
    have h4 : ‖z‖ + ‖z - 4‖ = 4 := by linarith
    have h1 : |z.re| ≤ ‖z‖ := Complex.abs_re_le_norm z
    have h2 : |z.re - 4| ≤ ‖z - 4‖ := by
      have := Complex.abs_re_le_norm (z - 4)
      simpa using this
    have h3 : (4 : ℝ) ≤ |z.re| + |z.re - 4| := by
      have := abs_add_le z.re (4 - z.re)
      rw [show z.re + (4 - z.re) = 4 by ring, abs_of_pos (by norm_num : (0 : ℝ) < 4),
        abs_sub_comm 4 z.re] at this
      exact this
    have hre1 : ‖z‖ = |z.re| := by linarith
    have hsum : |z.re| + |z.re - 4| = 4 := by linarith
    have him : z.im = 0 := by
      have hsq : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        ring
      have hsq2 : ‖z‖ ^ 2 = z.re ^ 2 := by
        rw [hre1, sq_abs]
      nlinarith
    have hre_ge : 0 ≤ z.re := by
      by_contra hlt
      push_neg at hlt
      rw [abs_of_neg hlt, abs_of_neg (by linarith : z.re - 4 < 0)] at hsum
      linarith
    have hre_le : z.re ≤ 4 := by
      by_contra hgt
      push_neg at hgt
      rw [abs_of_pos (by linarith : 0 < z.re), abs_of_pos (by linarith : 0 < z.re - 4)] at hsum
      linarith
    exact ⟨him, hre_ge, hre_le⟩
  · rintro ⟨him, hre0, hre4⟩
    have hz : z = (z.re : ℂ) := Complex.ext rfl (by simp [him])
    have h1 : ‖z‖ = z.re := by
      conv_lhs => rw [hz]
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hre0]
    have h2 : ‖z - 4‖ = 4 - z.re := by
      have : z - 4 = ((z.re - 4 : ℝ) : ℂ) := Complex.ext (by simp) (by simp [him])
      rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith)]
      ring
    linarith

private lemma obj_neg (lam : ℝ) (E : ℂ) : obj (-lam) (-E) = obj lam E := by
  unfold obj
  have h1 : (-E) ^ 2 + Complex.I * ↑(-lam) * (-E) = E ^ 2 + Complex.I * ↑lam * E := by
    push_cast; ring
  have h2 : (-E) ^ 2 - Complex.I * ↑(-lam) * (-E) = E ^ 2 - Complex.I * ↑lam * E := by
    push_cast; ring
  rw [h1, h2]

private lemma f_neg (lam : ℝ) : f (-lam) = f lam := by
  unfold f
  simp [abs_neg]

private lemma one_le_max_val (lam : ℝ) :
    1 ≤ max (1 + lam ^ 2) (|lam| + Real.sqrt (1 + lam ^ 2 / 2)) :=
  le_trans (by nlinarith) (le_max_left _ _)

private lemma f_nonneg (lam : ℝ) : 0 ≤ f lam :=
  Real.arcosh_nonneg (one_le_max_val lam)

private lemma obj_at_I_mul (lam : ℝ) :
    obj lam (Complex.I * (lam : ℂ)) = Real.arcosh (1 + lam ^ 2) := by
  unfold obj
  have hz2 : (Complex.I * (lam : ℂ)) ^ 2 - Complex.I * (lam : ℂ) * (Complex.I * (lam : ℂ)) = 0 := by
    ring
  have hz1 : (Complex.I * (lam : ℂ)) ^ 2 + Complex.I * (lam : ℂ) * (Complex.I * (lam : ℂ)) =
      ((-2 * lam ^ 2 : ℝ) : ℂ) := by
    have : Complex.I ^ 2 = -1 := Complex.I_sq
    push_cast
    linear_combination (2 * (lam : ℂ) ^ 2) * this
  have hg2 : g 0 = 0 := (g_eq_zero_iff 0).2 (by simp)
  rw [hz2, hg2, sub_zero, hz1]
  unfold g
  congr 1
  have h1 : ‖((-2 * lam ^ 2 : ℝ) : ℂ)‖ = 2 * lam ^ 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by nlinarith)]
    ring
  have h2 : ‖((-2 * lam ^ 2 : ℝ) : ℂ) - 4‖ = 2 * lam ^ 2 + 4 := by
    have : ((-2 * lam ^ 2 : ℝ) : ℂ) - 4 = ((-2 * lam ^ 2 - 4 : ℝ) : ℂ) := by push_cast; ring
    rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by nlinarith)]
    ring
  rw [h1, h2]
  ring

private lemma obj_at_t4 {lam : ℝ} (h0 : 0 ≤ lam) (h4 : lam ≤ 4) :
    obj lam ((Real.sqrt (4 - lam ^ 2 / 4) : ℂ) + Complex.I * ((lam / 2 : ℝ) : ℂ)) =
      Real.arcosh (lam + Real.sqrt (1 + lam ^ 2 / 2)) := by
  set a : ℝ := Real.sqrt (4 - lam ^ 2 / 4)
  have ha2 : a ^ 2 = 4 - lam ^ 2 / 4 := Real.sq_sqrt (by nlinarith)
  set E : ℂ := (a : ℂ) + Complex.I * ((lam / 2 : ℝ) : ℂ)
  have hE2 : E ^ 2 - Complex.I * (lam : ℂ) * E = 4 := by
    apply Complex.ext
    · simp [E, pow_two]; nlinarith [ha2]
    · simp [E, pow_two]; ring
  have hg2 : g (E ^ 2 - Complex.I * (lam : ℂ) * E) = 0 := by
    rw [hE2, g_eq_zero_iff]; norm_num
  unfold obj
  rw [hg2, sub_zero]
  set z : ℂ := E ^ 2 + Complex.I * (lam : ℂ) * E
  have hzre : z.re = 4 - lam ^ 2 := by
    simp [z, E, pow_two]; nlinarith [ha2]
  have hzim : z.im = 2 * lam * a := by
    simp [z, E, pow_two]; ring
  have hnorm1 : ‖z‖ = 4 * Real.sqrt (1 + lam ^ 2 / 2) := by
    have hsq : ‖z‖ ^ 2 = (4 * Real.sqrt (1 + lam ^ 2 / 2)) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, hzre, hzim, mul_pow,
        Real.sq_sqrt (by positivity)]
      nlinarith [ha2]
    nlinarith [norm_nonneg z, Real.sqrt_nonneg (1 + lam ^ 2 / 2)]
  have hnorm2 : ‖z - 4‖ = 4 * lam := by
    have hsq : ‖z - 4‖ ^ 2 = (4 * lam) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp [hzre, hzim]
      nlinarith [ha2]
    nlinarith [norm_nonneg (z - 4)]
  unfold g
  rw [hnorm1, hnorm2]
  congr 1
  ring

private lemma f_mem_range_of_nonneg {lam : ℝ} (h0 : 0 ≤ lam) :
    f lam ∈ Set.range (obj lam) := by
  unfold f
  rw [abs_of_nonneg h0]
  by_cases hcmp : lam + Real.sqrt (1 + lam ^ 2 / 2) ≤ 1 + lam ^ 2
  · rw [max_eq_left hcmp]
    exact ⟨Complex.I * (lam : ℂ), obj_at_I_mul lam⟩
  · push_neg at hcmp
    have h4 : lam ≤ 4 := by
      by_contra hgt
      push_neg at hgt
      have hsq : 1 + lam ^ 2 / 2 ≤ (1 + lam ^ 2 - lam) ^ 2 := by
        nlinarith [sq_nonneg lam, mul_pos (by linarith : 0 < lam) (by nlinarith : 0 < lam ^ 2 * (lam - 2) + 5 / 2 * lam - 2)]
      have hrt : Real.sqrt (1 + lam ^ 2 / 2) ≤ 1 + lam ^ 2 - lam :=
        (Real.sqrt_le_iff).2 ⟨by nlinarith, hsq⟩
      linarith
    rw [max_eq_right (le_of_lt hcmp)]
    exact ⟨_, obj_at_t4 h0 h4⟩

private lemma bound_on_K {lam : ℝ} (h0 : 0 ≤ lam) {E : ℂ}
    (hK : g (E ^ 2 - Complex.I * (lam : ℂ) * E) = 0) :
    g (E ^ 2 + Complex.I * (lam : ℂ) * E) ≤ f lam := by
  rw [g_eq_zero_iff] at hK
  rcases hK with ⟨him, hre0, hre4⟩
  set a : ℝ := E.re
  set b : ℝ := E.im
  have him' : a * (2 * b - lam) = 0 := by
    have : (E ^ 2 - Complex.I * (lam : ℂ) * E).im = a * (2 * b - lam) := by
      simp [a, b, pow_two]; ring
    linarith
  have ht : (E ^ 2 - Complex.I * (lam : ℂ) * E).re = a ^ 2 - b ^ 2 + lam * b := by
    simp [a, b, pow_two]
  set t : ℝ := (E ^ 2 - Complex.I * (lam : ℂ) * E).re
  set z : ℂ := E ^ 2 + Complex.I * (lam : ℂ) * E
  unfold g f
  rw [abs_of_nonneg h0, Real.arcosh_le_arcosh (by linarith [one_le_arg_g z])
    (by linarith [le_max_left (1 + lam ^ 2) (lam + Real.sqrt (1 + lam ^ 2 / 2)), sq_nonneg lam])]
  rcases mul_eq_zero.1 him' with ha0 | hb
  · have hb0 : 0 ≤ b := by nlinarith
    have hblam : b ≤ lam := by nlinarith
    have hzre : z.re = -(b ^ 2 + lam * b) := by
      simp [z, a, b, pow_two, ha0]; ring
    have hzim : z.im = 0 := by
      simp [z, a, pow_two, ha0]
    have hz : z = (z.re : ℂ) := Complex.ext rfl (by simp [hzim])
    have h1 : ‖z‖ = b ^ 2 + lam * b := by
      rw [hz, Complex.norm_real, Real.norm_eq_abs, hzre, abs_of_nonpos (by nlinarith)]
      ring
    have h2 : ‖z - 4‖ = b ^ 2 + lam * b + 4 := by
      have : z - 4 = ((z.re - 4 : ℝ) : ℂ) := Complex.ext (by simp) (by simp [hzim])
      rw [this, Complex.norm_real, Real.norm_eq_abs, hzre, abs_of_nonpos (by nlinarith)]
      ring
    rw [h1, h2]
    refine le_trans ?_ (le_max_left _ _)
    nlinarith
  · have hb' : b = lam / 2 := by linarith
    have ha2 : a ^ 2 = t - lam ^ 2 / 4 := by nlinarith
    have hzre : z.re = t - lam ^ 2 := by
      have : z.re = a ^ 2 - b ^ 2 - lam * b := by simp [z, a, b, pow_two]; ring
      nlinarith
    have hzim : z.im = 2 * lam * a := by
      have : z.im = 2 * a * b + lam * a := by simp [z, a, b, pow_two]; ring
      nlinarith
    have hnorm1_sq : ‖z‖ ^ 2 = t ^ 2 + 2 * lam ^ 2 * t := by
      rw [Complex.sq_norm, Complex.normSq_apply, hzre, hzim]
      nlinarith [ha2]
    have hnorm2_sq : ‖z - 4‖ ^ 2 = (4 - t) ^ 2 + 2 * lam ^ 2 * (t + 4) := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp [hzre, hzim]
      nlinarith [ha2]
    have hnorm1_le : ‖z‖ ≤ t + lam ^ 2 := by
      nlinarith [norm_nonneg z]
    have h1 : ‖z‖ + (4 - t) ≤ 4 * Real.sqrt (1 + lam ^ 2 / 2) := by
      have hsq : (‖z‖ + (4 - t)) ^ 2 ≤ (4 * Real.sqrt (1 + lam ^ 2 / 2)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity)]
        nlinarith only [hnorm1_sq, hnorm1_le, hre4]
      nlinarith only [hsq, norm_nonneg z, Real.sqrt_nonneg (1 + lam ^ 2 / 2), hre4]
    have h2 : ‖z - 4‖ ≤ 4 * lam + (4 - t) := by
      have hsq : ‖z - 4‖ ^ 2 ≤ (4 * lam + (4 - t)) ^ 2 := by
        nlinarith only [hnorm2_sq, h0, hre4]
      nlinarith only [hsq, norm_nonneg (z - 4), h0, hre4]
    refine le_trans ?_ (le_max_right _ _)
    linarith

private noncomputable def Phi (z : ℂ) : ℂ :=
  (1 + Complex.exp (Complex.log ((z - 4) / z) / 2)) /
  (1 - Complex.exp (Complex.log ((z - 4) / z) / 2))

private lemma div_mem_slitPlane {z : ℂ} (hg : 0 < g z) :
    z ≠ 0 ∧ (z - 4) / z ∈ Complex.slitPlane := by
  have hne : z ≠ 0 := by
    intro h0
    rw [h0] at hg
    have : g 0 = 0 := (g_eq_zero_iff 0).2 (by simp)
    linarith
  refine ⟨hne, ?_⟩
  rw [Complex.mem_slitPlane_iff]
  by_contra hnot
  push_neg at hnot
  rcases hnot with ⟨hre, him⟩
  have h1 : ((z - 4) / z).re = (z.re ^ 2 + z.im ^ 2 - 4 * z.re) / Complex.normSq z := by
    rw [Complex.div_re]
    simp [Complex.normSq_apply]
    ring
  have h2 : ((z - 4) / z).im = (4 * z.im) / Complex.normSq z := by
    rw [Complex.div_im]
    simp [Complex.normSq_apply]
    ring
  have hns : 0 < Complex.normSq z := Complex.normSq_pos.2 hne
  have hzim : z.im = 0 := by
    rw [h2, div_eq_zero_iff] at him
    rcases him with h | h
    · linarith
    · linarith
  have hzre : z.re ^ 2 - 4 * z.re ≤ 0 := by
    rw [h1, hzim, div_le_iff₀ hns, zero_mul] at hre
    linarith
  have h0 : g z = 0 := (g_eq_zero_iff z).2 ⟨hzim, by nlinarith, by nlinarith⟩
  linarith

private lemma exp_half_log_re_pos {w : ℂ} (hw : w ∈ Complex.slitPlane) :
    0 < (Complex.exp (Complex.log w / 2)).re := by
  rw [Complex.exp_re]
  apply mul_pos (Real.exp_pos _)
  apply Real.cos_pos_of_mem_Ioo
  have h1 : -Real.pi < (Complex.log w).im := Complex.neg_pi_lt_log_im w
  have h2 : (Complex.log w).im ≤ Real.pi := Complex.log_im_le_pi w
  have h3 : (Complex.log w).im ≠ Real.pi := by
    rw [Complex.log_im]
    exact (Complex.mem_slitPlane_iff_arg.1 hw).1
  have him : (Complex.log w / 2).im = (Complex.log w).im / 2 := by
    simp [Complex.div_ofNat_im]
  rw [him]
  exact ⟨by linarith, by linarith [lt_of_le_of_ne h2 h3]⟩

private lemma Phi_differentiableAt {z : ℂ} (hg : 0 < g z) :
    DifferentiableAt ℂ Phi z := by
  obtain ⟨hne, hslit⟩ := div_mem_slitPlane hg
  have hdiv : DifferentiableAt ℂ (fun u : ℂ => (u - 4) / u) z :=
    (differentiableAt_id.sub (differentiableAt_const 4)).div differentiableAt_id hne
  have hlog : DifferentiableAt ℂ (fun u : ℂ => Complex.log ((u - 4) / u)) z :=
    hdiv.clog hslit
  have hexp : DifferentiableAt ℂ (fun u : ℂ => Complex.exp (Complex.log ((u - 4) / u) / 2)) z :=
    (hlog.div_const 2).cexp
  have hden : 1 - Complex.exp (Complex.log ((z - 4) / z) / 2) ≠ 0 := by
    intro h0
    have h1 : Complex.exp (Complex.log ((z - 4) / z) / 2) = 1 := sub_eq_zero.1 h0 |>.symm
    have hsq : Complex.exp (Complex.log ((z - 4) / z) / 2) ^ 2 = (z - 4) / z := by
      rw [← Complex.exp_nat_mul]
      have : ((2 : ℕ) : ℂ) * (Complex.log ((z - 4) / z) / 2) = Complex.log ((z - 4) / z) := by
        push_cast; ring
      rw [this, Complex.exp_log (Complex.mem_slitPlane_iff_arg.1 hslit).2]
    rw [h1, one_pow] at hsq
    have hmul := (div_eq_iff hne).1 hsq.symm
    have h4 : (4 : ℂ) = 0 := by linear_combination -hmul
    norm_num at h4
  exact ((differentiableAt_const 1).add hexp).div ((differentiableAt_const 1).sub hexp) hden

private lemma norm_Phi_eq_exp_g {z : ℂ} (hg : 0 < g z) :
    ‖Phi z‖ = Real.exp (g z) := by
  obtain ⟨hne, hslit⟩ := div_mem_slitPlane hg
  set s : ℂ := Complex.exp (Complex.log ((z - 4) / z) / 2)
  have hsre : 0 < s.re := exp_half_log_re_pos hslit
  have hs2 : s ^ 2 = (z - 4) / z := by
    rw [show s ^ 2 = Complex.exp ((2 : ℕ) * (Complex.log ((z - 4) / z) / 2)) from
      (Complex.exp_nat_mul _ 2).symm]
    have : ((2 : ℕ) : ℂ) * (Complex.log ((z - 4) / z) / 2) = Complex.log ((z - 4) / z) := by
      push_cast; ring
    rw [this, Complex.exp_log (Complex.mem_slitPlane_iff_arg.1 hslit).2]
  have h1s2 : 1 - s ^ 2 = 4 / z := by
    rw [hs2]
    field_simp [hne]
    ring
  have hden : 1 - s ≠ 0 := by
    intro h0
    have : 1 - s ^ 2 = 0 := by rw [show 1 - s ^ 2 = (1 - s) * (1 + s) by ring, h0, zero_mul]
    rw [h1s2] at this
    have : (4 : ℂ) = 0 := (div_eq_zero_iff.1 this).resolve_right hne
    norm_num at this
  have hnum : 1 + s ≠ 0 := by
    intro h0
    have := congrArg Complex.re h0
    simp at this
    linarith
  set w : ℂ := Phi z
  have hw_def : w = (1 + s) / (1 - s) := rfl
  have hw_ne : w ≠ 0 := div_ne_zero hnum hden
  have hgt1 : 1 < ‖w‖ := by
    rw [hw_def, norm_div]
    have hlt : ‖1 - s‖ < ‖1 + s‖ := by
      have hsq : ‖1 - s‖ ^ 2 < ‖1 + s‖ ^ 2 := by
        rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
        simp
        linarith
      nlinarith [norm_nonneg (1 - s), norm_nonneg (1 + s)]
    exact (one_lt_div (norm_pos_iff.2 hden)).2 hlt
  have hz_w : z = (w + 1) ^ 2 / w := by
    have h1 : w + 1 = 2 / (1 - s) := by
      rw [hw_def]; field_simp [hden]; ring
    rw [h1, hw_def]
    have h4 : z * (1 - s ^ 2) = 4 := by
      rw [h1s2]; field_simp [hne]
    field_simp [hden, hnum]
    linear_combination h4
  have hz4_w : z - 4 = (w - 1) ^ 2 / w := by
    rw [hz_w]
    field_simp [hw_ne]
    ring
  have hnorm_sum : (‖z‖ + ‖z - 4‖) / 4 = Real.cosh (Real.log ‖w‖) := by
    rw [hz4_w, hz_w, norm_div, norm_div, norm_pow, norm_pow]
    have hpar : ‖w + 1‖ ^ 2 + ‖w - 1‖ ^ 2 = 2 * (‖w‖ ^ 2 + 1) := by
      rw [Complex.sq_norm, Complex.sq_norm, Complex.sq_norm,
        Complex.normSq_apply, Complex.normSq_apply, Complex.normSq_apply]
      simp
      ring
    have hw_pos : 0 < ‖w‖ := lt_trans zero_lt_one hgt1
    rw [Real.cosh_eq, Real.exp_log hw_pos, Real.exp_neg, Real.exp_log hw_pos]
    field_simp [ne_of_gt hw_pos]
    linarith [hpar]
  have hgz : g z = Real.log ‖w‖ := by
    unfold g
    rw [hnorm_sum, Real.arcosh_cosh (Real.log_nonneg (le_of_lt hgt1))]
  rw [hgz, Real.exp_log (lt_trans zero_lt_one hgt1)]

private lemma obj_le_on_sphere {lam L : ℝ} (h0 : 0 ≤ lam) (hL : 0 < L) :
    ∃ R0 : ℝ, 0 < R0 ∧ ∀ E : ℂ, R0 ≤ ‖E‖ → obj lam E ≤ L := by
  have heL : 1 < Real.exp L := Real.one_lt_exp_iff.2 hL
  set R0 : ℝ := max (lam + 10) ((2 * lam + 6) / (Real.exp L - 1) + lam + 10)
  have hR0_pos : 0 < R0 := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  refine ⟨R0, hR0_pos, fun E hE => ?_⟩
  have hR1 : lam + 10 ≤ ‖E‖ := le_trans (le_max_left _ _) hE
  have hR2 : (2 * lam + 6) / (Real.exp L - 1) + lam + 10 ≤ ‖E‖ :=
    le_trans (le_max_right _ _) hE
  set z1 : ℂ := E ^ 2 + Complex.I * (lam : ℂ) * E
  set z2 : ℂ := E ^ 2 - Complex.I * (lam : ℂ) * E
  set x1 : ℝ := (‖z1‖ + ‖z1 - 4‖) / 4
  set x2 : ℝ := (‖z2‖ + ‖z2 - 4‖) / 4
  have hx1_ge : 1 ≤ x1 := one_le_arg_g z1
  have hx2_ge : 1 ≤ x2 := one_le_arg_g z2
  have hz1_ub : ‖z1‖ ≤ ‖E‖ ^ 2 + lam * ‖E‖ := by
    calc ‖z1‖ ≤ ‖E ^ 2‖ + ‖Complex.I * (lam : ℂ) * E‖ := norm_add_le _ _
      _ = ‖E‖ ^ 2 + lam * ‖E‖ := by
        rw [norm_pow, norm_mul, norm_mul, Complex.norm_I, one_mul,
          Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h0]
  have hz1_4_ub : ‖z1 - 4‖ ≤ ‖z1‖ + 4 := by
    calc ‖z1 - 4‖ ≤ ‖z1‖ + ‖(4 : ℂ)‖ := norm_sub_le _ _
      _ = ‖z1‖ + 4 := by norm_num
  have hx1_ub : x1 ≤ (‖E‖ ^ 2 + lam * ‖E‖ + 2) / 2 := by
    unfold x1; linarith
  have hz2_lb : ‖E‖ ^ 2 - lam * ‖E‖ ≤ ‖z2‖ := by
    have := norm_sub_norm_le (E ^ 2) (Complex.I * (lam : ℂ) * E)
    rw [norm_pow, norm_mul, norm_mul, Complex.norm_I, one_mul,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h0] at this
    exact this
  have hz2_4_lb : ‖z2‖ - 4 ≤ ‖z2 - 4‖ := by
    have := norm_sub_norm_le z2 (4 : ℂ)
    norm_num at this
    linarith
  have hx2_lb : (‖E‖ ^ 2 - lam * ‖E‖ - 2) / 2 ≤ x2 := by
    unfold x2; linarith
  have hexp1 : Real.exp (g z1) ≤ 2 * x1 := by
    unfold g
    rw [Real.exp_arcosh hx1_ge]
    have : Real.sqrt (x1 ^ 2 - 1) ≤ x1 := (Real.sqrt_le_iff).2 ⟨by linarith, by nlinarith⟩
    linarith
  have hexp2 : 2 * x2 - 1 ≤ Real.exp (g z2) := by
    unfold g
    rw [Real.exp_arcosh hx2_ge]
    have hx2_2 : 2 ≤ x2 := by nlinarith
    have : x2 - 1 ≤ Real.sqrt (x2 ^ 2 - 1) := by
      rw [Real.le_sqrt (by linarith) (by nlinarith)]
      nlinarith
    linarith
  have hden_pos : 0 < 2 * x2 - 1 := by nlinarith
  have hnum_le : 2 * x1 ≤ (2 * x2 - 1) * Real.exp L := by
    have hdiff : 2 * lam + 6 ≤ (‖E‖ - lam - 1) * (Real.exp L - 1) := by
      have h1 : (2 * lam + 6) / (Real.exp L - 1) ≤ ‖E‖ - lam - 1 := by linarith
      exact (div_le_iff₀ (by linarith)).1 h1
    have hE_ge : 10 ≤ ‖E‖ := by linarith
    have hmul : (2 * lam + 6) * ‖E‖ ≤ (‖E‖ ^ 2 - lam * ‖E‖ - ‖E‖) * (Real.exp L - 1) := by
      have := mul_le_mul_of_nonneg_right hdiff (by linarith : 0 ≤ ‖E‖)
      linarith
    have hkey : ‖E‖ ^ 2 + lam * ‖E‖ + 2 ≤ (‖E‖ ^ 2 - lam * ‖E‖ - 3) * Real.exp L := by
      nlinarith only [hmul, hE_ge, heL, h0]
    nlinarith only [hkey, hx1_ub, hx2_lb, heL]
  have hratio : Real.exp (obj lam E) ≤ Real.exp L := by
    unfold obj
    rw [Real.exp_sub]
    exact (div_le_iff₀ (Real.exp_pos _)).2 (by nlinarith [hexp1, hexp2, hnum_le, Real.exp_pos L])
  exact Real.exp_le_exp.1 hratio

private lemma obj_le_f_of_nonneg {lam : ℝ} (h0 : 0 ≤ lam) (E0 : ℂ) :
    obj lam E0 ≤ f lam := by
  apply le_of_forall_pos_le_add
  intro ε hε
  set L : ℝ := f lam + ε
  have hL : 0 < L := by linarith [f_nonneg lam]
  set g1 : ℂ → ℝ := fun E => g (E ^ 2 + Complex.I * (lam : ℂ) * E)
  set g2 : ℂ → ℝ := fun E => g (E ^ 2 - Complex.I * (lam : ℂ) * E)
  have hg1_cont : Continuous g1 := continuous_g.comp (by fun_prop)
  have hg2_cont : Continuous g2 := continuous_g.comp (by fun_prop)
  -- Step 1: Compactness of K1 = {E | g2 E ≤ 1} \ {E | g1 E < L} gives δ > 0
  set V : Set ℂ := {E | g1 E < L}
  have hV_open : IsOpen V := isOpen_lt hg1_cont continuous_const
  set K1 : Set ℂ := {E | g2 E ≤ 1}
  have hK1_closed : IsClosed K1 := isClosed_le hg2_cont continuous_const
  have hK1_bdd : Bornology.IsBounded K1 := by
    refine Metric.isBounded_iff_subset_closedBall 0 |>.2 ⟨lam + 10, fun E hE => ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    by_contra hgt
    push_neg at hgt
    have hz2 : ‖E‖ ^ 2 - lam * ‖E‖ ≤ ‖E ^ 2 - Complex.I * (lam : ℂ) * E‖ := by
      have := norm_sub_norm_le (E ^ 2) (Complex.I * (lam : ℂ) * E)
      rw [norm_pow, norm_mul, norm_mul, Complex.norm_I, one_mul,
        Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h0] at this
      exact this
    have hx2 : 20 ≤ (‖E ^ 2 - Complex.I * (lam : ℂ) * E‖ +
        ‖E ^ 2 - Complex.I * (lam : ℂ) * E - 4‖) / 4 := by
      have := norm_nonneg (E ^ 2 - Complex.I * (lam : ℂ) * E - 4)
      nlinarith
    have hcosh : Real.cosh 1 < 20 := by
      rw [Real.cosh_eq]
      have h1 : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
      have h2 : Real.exp (-1) < 1 := Real.exp_lt_one_iff.2 (by norm_num)
      linarith
    have hg2_gt : 1 < g2 E := by
      change 1 < Real.arcosh _
      rw [← Real.arcosh_cosh (by norm_num : (0 : ℝ) ≤ 1)]
      exact (Real.arcosh_lt_arcosh (Real.cosh_pos 1) (by linarith)).2 (by linarith)
    exact absurd hE (not_le.2 hg2_gt)
  have hcomp : IsCompact (K1 \ V) :=
    Metric.isCompact_of_isClosed_isBounded (hK1_closed.sdiff hV_open) (hK1_bdd.subset Set.sdiff_subset)
  have hdelta_ex : ∃ δ : ℝ, 0 < δ ∧ ∀ E : ℂ, g2 E ≤ δ → g1 E < L := by
    by_cases hne : (K1 \ V).Nonempty
    · obtain ⟨E1, hE1_mem, hE1_min⟩ := hcomp.exists_isMinOn hne hg2_cont.continuousOn
      have hg2_pos : 0 < g2 E1 := by
        by_contra hle
        have hzero : g2 E1 = 0 := le_antisymm (not_lt.1 hle) (g_nonneg _)
        have hle_f : g1 E1 ≤ f lam := bound_on_K h0 hzero
        have : E1 ∈ V := show g1 E1 < L by linarith
        exact hE1_mem.2 this
      refine ⟨min 1 (g2 E1 / 2), lt_min zero_lt_one (by linarith), fun E hE => ?_⟩
      by_contra hnotV
      have hEK1 : E ∈ K1 := le_trans hE (min_le_left _ _)
      have hge : g2 E1 ≤ g2 E := hE1_min ⟨hEK1, hnotV⟩
      linarith [min_le_right (1 : ℝ) (g2 E1 / 2)]
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      refine ⟨1, zero_lt_one, fun E hE => ?_⟩
      by_contra hnotV
      have : E ∈ K1 \ V := ⟨hE, hnotV⟩
      rw [hne] at this
      exact this
  obtain ⟨δ, hδ_pos, hδ_imp⟩ := hdelta_ex
  -- Step 2: Check boundary cases for E0
  by_cases hE0_2 : g2 E0 ≤ δ
  · have h1 : g1 E0 < L := hδ_imp E0 hE0_2
    have h2 : 0 ≤ g2 E0 := g_nonneg _
    change g1 E0 - g2 E0 ≤ L
    linarith
  by_cases hE0_1 : g1 E0 ≤ δ
  · push_neg at hE0_2
    change g1 E0 - g2 E0 ≤ L
    linarith
  push_neg at hE0_1 hE0_2
  -- Step 3: Choose large radius R
  obtain ⟨R0, hR0_pos, hR0⟩ := obj_le_on_sphere h0 hL
  set R : ℝ := max R0 (‖E0‖ + 1)
  have hR_gt : ‖E0‖ < R := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  have hR_ge : R0 ≤ R := le_max_left _ _
  -- Step 4: Apply Maximum Modulus Principle on U
  set U : Set ℂ := {E | ‖E‖ < R ∧ δ < g1 E ∧ δ < g2 E}
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_norm continuous_const).inter
      ((isOpen_lt continuous_const hg1_cont).inter (isOpen_lt continuous_const hg2_cont))
  have hU_bdd : Bornology.IsBounded U := by
    refine (Metric.isBounded_iff_subset_closedBall 0).2 ⟨R, fun E hE => ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    exact le_of_lt hE.1
  have hcl_sub : closure U ⊆ {E | ‖E‖ ≤ R ∧ δ ≤ g1 E ∧ δ ≤ g2 E} := by
    refine closure_minimal (fun E hE => ⟨le_of_lt hE.1, le_of_lt hE.2.1, le_of_lt hE.2.2⟩) ?_
    exact (isClosed_le continuous_norm continuous_const).inter
      ((isClosed_le continuous_const hg1_cont).inter (isClosed_le continuous_const hg2_cont))
  set F : ℂ → ℂ := fun E =>
    Phi (E ^ 2 + Complex.I * (lam : ℂ) * E) / Phi (E ^ 2 - Complex.I * (lam : ℂ) * E)
  have hF_diff : DifferentiableOn ℂ F (closure U) := by
    intro E hE
    have hE' := hcl_sub hE
    have hg1_pos : 0 < g1 E := lt_of_lt_of_le hδ_pos hE'.2.1
    have hg2_pos : 0 < g2 E := lt_of_lt_of_le hδ_pos hE'.2.2
    have hd1 : DifferentiableAt ℂ (fun u : ℂ => Phi (u ^ 2 + Complex.I * (lam : ℂ) * u)) E :=
      DifferentiableAt.comp (f := fun u : ℂ => u ^ 2 + Complex.I * (lam : ℂ) * u) E
        (Phi_differentiableAt hg1_pos)
        ((differentiableAt_id.pow 2).add ((differentiableAt_const _).mul differentiableAt_id))
    have hd2 : DifferentiableAt ℂ (fun u : ℂ => Phi (u ^ 2 - Complex.I * (lam : ℂ) * u)) E :=
      DifferentiableAt.comp (f := fun u : ℂ => u ^ 2 - Complex.I * (lam : ℂ) * u) E
        (Phi_differentiableAt hg2_pos)
        ((differentiableAt_id.pow 2).sub ((differentiableAt_const _).mul differentiableAt_id))
    have hne2 : Phi (E ^ 2 - Complex.I * (lam : ℂ) * E) ≠ 0 := by
      intro h0'
      have := norm_Phi_eq_exp_g hg2_pos
      rw [h0', norm_zero] at this
      linarith [Real.exp_pos (g2 E)]
    exact (hd1.div hd2 hne2).differentiableWithinAt
  have hF_norm : ∀ E ∈ closure U, ‖F E‖ = Real.exp (obj lam E) := by
    intro E hE
    have hE' := hcl_sub hE
    have hg1_pos : 0 < g1 E := lt_of_lt_of_le hδ_pos hE'.2.1
    have hg2_pos : 0 < g2 E := lt_of_lt_of_le hδ_pos hE'.2.2
    change ‖Phi (E ^ 2 + Complex.I * (lam : ℂ) * E) / Phi (E ^ 2 - Complex.I * (lam : ℂ) * E)‖ = _
    rw [norm_div, norm_Phi_eq_exp_g hg1_pos, norm_Phi_eq_exp_g hg2_pos, ← Real.exp_sub]
    rfl
  have hbd : ∀ E ∈ frontier U, ‖F E‖ ≤ Real.exp L := by
    intro E hE
    have hEcl : E ∈ closure U := hE.1
    rw [hF_norm E hEcl]
    apply Real.exp_le_exp.2
    have hE' := hcl_sub hEcl
    have hnotU : E ∉ U := by
      rw [frontier, hU_open.interior_eq] at hE
      exact hE.2
    by_cases h1 : ‖E‖ = R
    · exact hR0 E (by linarith)
    have h1' : ‖E‖ < R := lt_of_le_of_ne hE'.1 h1
    by_cases h2 : g1 E = δ
    · change g1 E - g2 E ≤ L
      linarith [hE'.2.2]
    have h2' : δ < g1 E := lt_of_le_of_ne hE'.2.1 (Ne.symm h2)
    have h3 : g2 E = δ := by
      by_contra hne3
      exact hnotU ⟨h1', h2', lt_of_le_of_ne hE'.2.2 (Ne.symm hne3)⟩
    have hlt : g1 E < L := hδ_imp E (le_of_eq h3)
    change g1 E - g2 E ≤ L
    linarith [g_nonneg (E ^ 2 - Complex.I * (lam : ℂ) * E)]
  have hE0_cl : E0 ∈ closure U := subset_closure ⟨hR_gt, hE0_1, hE0_2⟩
  have hmax := Complex.norm_le_of_forall_mem_frontier_norm_le hU_bdd hF_diff.diffContOnCl hbd hE0_cl
  rw [hF_norm E0 hE0_cl] at hmax
  exact Real.exp_le_exp.1 hmax

theorem OMA.solution : type_of% @OMA.S_mo_407264.main := by
  intro lam
  by_cases h0 : 0 ≤ lam
  · exact ⟨f_mem_range_of_nonneg h0, by rintro _ ⟨E, rfl⟩; exact obj_le_f_of_nonneg h0 E⟩
  · push_neg at h0
    have h0' : 0 ≤ -lam := by linarith
    rw [← f_neg lam]
    refine ⟨?_, ?_⟩
    · obtain ⟨E, hE⟩ := f_mem_range_of_nonneg h0'
      exact ⟨-E, by rw [← obj_neg lam (-E), neg_neg, hE]⟩
    · rintro _ ⟨E, rfl⟩
      rw [← obj_neg lam E]
      exact obj_le_f_of_nonneg h0' (-E)
