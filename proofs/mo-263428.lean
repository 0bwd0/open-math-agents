import OMAStatements.S_mo_263428
import Mathlib

open OMA.S_mo_263428 Filter Topology

private lemma arg_of_re_pos {z : ℂ} (hz : 0 < z.re) :
    z.arg = Real.arctan (z.im / z.re) := by
  have hz0 : z ≠ 0 := by
    intro h
    rw [h, Complex.zero_re] at hz
    exact lt_irrefl 0 hz
  have hcos : 0 < Real.cos z.arg := by
    rw [Complex.cos_arg hz0]
    exact div_pos hz (norm_pos_iff.mpr hz0)
  have hlt : z.arg < Real.pi / 2 := by
    by_contra h
    push Not at h
    have hle : Real.cos z.arg ≤ Real.cos (Real.pi / 2) :=
      Real.strictAntiOn_cos.antitoneOn
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
        ⟨by linarith [Real.pi_pos], Complex.arg_le_pi z⟩ h
    rw [Real.cos_pi_div_two] at hle
    linarith
  have hgt : -(Real.pi / 2) < z.arg := by
    by_contra h
    push Not at h
    have hle : Real.cos (-z.arg) ≤ Real.cos (Real.pi / 2) :=
      Real.strictAntiOn_cos.antitoneOn
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
        ⟨by linarith [Real.pi_pos], by linarith [Complex.neg_pi_lt_arg z]⟩
        (by linarith)
    rw [Real.cos_neg, Real.cos_pi_div_two] at hle
    linarith
  exact (Real.arctan_eq_of_tan_eq (Complex.tan_arg z) ⟨hgt, hlt⟩).symm

private lemma norm_cpow_formula (a b c d : ℝ) (hc : 0 < c) :
    ‖((c : ℂ) + (d : ℂ) * Complex.I) ^ ((a : ℂ) + (b : ℂ) * Complex.I)‖ =
      (c ^ 2 + d ^ 2) ^ (a / 2) * Real.exp (-b * Real.arctan (d / c)) := by
  set z : ℂ := (c : ℂ) + (d : ℂ) * Complex.I
  set s : ℂ := (a : ℂ) + (b : ℂ) * Complex.I
  have hzre : z.re = c := by simp [z]
  have hzim : z.im = d := by simp [z]
  have hsre : s.re = a := by simp [s]
  have hsim : s.im = b := by simp [s]
  have hz0 : z ≠ 0 := by
    intro h
    rw [h, Complex.zero_re] at hzre
    linarith
  have harg : z.arg = Real.arctan (d / c) := by
    rw [arg_of_re_pos (by linarith), hzre, hzim]
  have hnorm : ‖z‖ = Real.sqrt (c ^ 2 + d ^ 2) := by
    rw [Complex.norm_def, Complex.normSq_apply, hzre, hzim]
    ring_nf
  rw [Complex.norm_cpow_of_ne_zero hz0 s, hsre, hsim, harg, hnorm,
    Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity), div_eq_mul_inv, ← Real.exp_neg]
  congr 1
  · congr 1
    ring
  · congr 1
    ring

private lemma summable_exp_real (r : ℝ) :
    Summable (fun n : ℕ => r ^ n / (n.factorial : ℝ)) := by
  exact (NormedSpace.expSeries_div_hasSum_exp r).summable

private lemma hasSum_exp_complex (w : ℂ) :
    HasSum (fun n : ℕ => w ^ n / (n.factorial : ℂ)) (Complex.exp w) := by
  rw [Complex.exp_eq_exp_ℂ]
  exact NormedSpace.expSeries_div_hasSum_exp w

private lemma series_error_bound (a b : ℝ) (hb : b ≠ 0) (z : ℂ) :
    let s : ℂ := (a : ℂ) + (b : ℂ) * Complex.I
    ‖s * (∑' n : ℕ, (-z) ^ n / ((n.factorial : ℂ) * (s + n))) - Complex.exp (-z)‖ ≤
      (‖z‖ * Real.exp ‖z‖) / |b| := by
  intro s
  have hbpos : 0 < |b| := abs_pos.mpr hb
  have hnorm_ge : ∀ n : ℕ, |b| ≤ ‖s + (n : ℂ)‖ := by
    intro n
    have him : (s + (n : ℂ)).im = b := by simp [s]
    simpa [him] using Complex.abs_im_le_norm (s + (n : ℂ))
  have hne : ∀ n : ℕ, s + (n : ℂ) ≠ 0 := by
    intro n h
    have h1 := hnorm_ge n
    rw [h, norm_zero] at h1
    linarith
  set f : ℕ → ℂ := fun n => (-z) ^ n / ((n.factorial : ℂ) * (s + n))
  set g : ℕ → ℂ := fun n => (-z) ^ n / (n.factorial : ℂ)
  have hg : HasSum g (Complex.exp (-z)) := hasSum_exp_complex (-z)
  have hf_sum : Summable f := by
    apply Summable.of_norm_bounded (g := fun n : ℕ => (‖z‖ ^ n / (n.factorial : ℝ)) / |b|)
    · exact (summable_exp_real ‖z‖).div_const |b|
    · intro n
      simp only [f, norm_div, norm_pow, norm_neg, norm_mul, Complex.norm_natCast]
      rw [div_div]
      apply div_le_div_of_nonneg_left (pow_nonneg (norm_nonneg z) n)
      · exact mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos n)) hbpos
      · exact mul_le_mul_of_nonneg_left (hnorm_ge n) (Nat.cast_nonneg _)
  have hdiff_eq : s * (∑' n, f n) - Complex.exp (-z) = ∑' n, (s * f n - g n) := by
    rw [← tsum_mul_left, ← hg.tsum_eq, ← (hf_sum.mul_left s).tsum_sub hg.summable]
  rw [hdiff_eq]
  have hterm : ∀ n : ℕ, s * f n - g n = (-z) ^ n * (-(n : ℂ)) / ((n.factorial : ℂ) * (s + n)) := by
    intro n
    simp only [f, g]
    have hfac : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hsn : s + (n : ℂ) ≠ 0 := hne n
    field_simp
    ring
  have hbound_sum : Summable (fun n : ℕ => (‖z‖ ^ n * (n : ℝ) / (n.factorial : ℝ)) / |b|) := by
    have h1 : Summable (fun k : ℕ => ‖z‖ * (‖z‖ ^ k / (k.factorial : ℝ))) :=
      (summable_exp_real ‖z‖).mul_left ‖z‖
    have h2 : Summable (fun n : ℕ => ‖z‖ ^ n * (n : ℝ) / (n.factorial : ℝ)) := by
      rw [← summable_nat_add_iff 1]
      refine h1.congr fun k => ?_
      rw [pow_succ', Nat.factorial_succ, Nat.cast_mul]
      have hk : (k + 1 : ℝ) ≠ 0 := by positivity
      field_simp
    exact h2.div_const |b|
  have hnorm_le : ∀ n : ℕ, ‖s * f n - g n‖ ≤ (‖z‖ ^ n * (n : ℝ) / (n.factorial : ℝ)) / |b| := by
    intro n
    rw [hterm n]
    simp only [norm_div, norm_mul, norm_pow, norm_neg, Complex.norm_natCast]
    rw [div_div]
    apply div_le_div_of_nonneg_left (by positivity)
    · exact mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos n)) hbpos
    · exact mul_le_mul_of_nonneg_left (hnorm_ge n) (Nat.cast_nonneg _)
  have hdiff_norm_sum : Summable (fun n : ℕ => ‖s * f n - g n‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hnorm_le hbound_sum
  calc
    ‖∑' n, (s * f n - g n)‖
        ≤ ∑' n, ‖s * f n - g n‖ := norm_tsum_le_tsum_norm hdiff_norm_sum
    _ ≤ ∑' n : ℕ, (‖z‖ ^ n * (n : ℝ) / (n.factorial : ℝ)) / |b| :=
          hdiff_norm_sum.tsum_le_tsum hnorm_le hbound_sum
    _ = (∑' n : ℕ, ‖z‖ ^ n * (n : ℝ) / (n.factorial : ℝ)) / |b| := tsum_div_const
    _ = (‖z‖ * Real.exp ‖z‖) / |b| := by
          congr 1
          have h2 : Summable (fun n : ℕ => ‖z‖ ^ n * (n : ℝ) / (n.factorial : ℝ)) := by
            have h1 : Summable (fun k : ℕ => ‖z‖ * (‖z‖ ^ k / (k.factorial : ℝ))) :=
              (summable_exp_real ‖z‖).mul_left ‖z‖
            rw [← summable_nat_add_iff 1]
            refine h1.congr fun k => ?_
            rw [pow_succ', Nat.factorial_succ, Nat.cast_mul]
            have hk : (k + 1 : ℝ) ≠ 0 := by positivity
            field_simp
          rw [h2.tsum_eq_zero_add]
          simp only [Nat.cast_zero, mul_zero, zero_div, zero_add]
          have hcongr : (fun k : ℕ => ‖z‖ ^ (k + 1) * ((k + 1 : ℕ) : ℝ) / ((k + 1).factorial : ℝ)) =
              (fun k : ℕ => ‖z‖ * (‖z‖ ^ k / (k.factorial : ℝ))) := by
            ext k
            rw [pow_succ', Nat.factorial_succ, Nat.cast_mul]
            have hk : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
            field_simp
          rw [hcongr, tsum_mul_left]
          have hexp : HasSum (fun k : ℕ => ‖z‖ ^ k / (k.factorial : ℝ)) (Real.exp ‖z‖) := by
            rw [Real.exp_eq_exp_ℝ]
            exact NormedSpace.expSeries_div_hasSum_exp ‖z‖
          rw [hexp.tsum_eq]

private lemma tendsto_abs_cocompact :
    Tendsto (fun b : ℝ => |b|) (cocompact ℝ) atTop := by
  rw [cocompact_eq_atBot_atTop, tendsto_sup]
  refine ⟨?_, ?_⟩
  · exact tendsto_abs_atBot_atTop
  · exact tendsto_abs_atTop_atTop

private lemma tendsto_abs_div_norm (a : ℝ) :
    Tendsto (fun b : ℝ => |b| / ‖(a : ℂ) + (b : ℂ) * Complex.I‖) (cocompact ℝ) (𝓝 1) := by
  have habs : Tendsto (fun b : ℝ => |b|) (cocompact ℝ) atTop := tendsto_abs_cocompact
  have h1 : Tendsto (fun b : ℝ => a / |b|) (cocompact ℝ) (𝓝 0) :=
    tendsto_const_nhds.div_atTop habs
  have h2 : Tendsto (fun b : ℝ => Real.sqrt ((a / |b|) ^ 2 + 1)) (cocompact ℝ) (𝓝 1) := by
    have hsq : Tendsto (fun b : ℝ => (a / |b|) ^ 2 + 1) (cocompact ℝ) (𝓝 (0 ^ 2 + 1)) :=
      (h1.pow 2).add tendsto_const_nhds
    simpa using hsq.sqrt
  have hinv : Tendsto (fun b : ℝ => (Real.sqrt ((a / |b|) ^ 2 + 1))⁻¹) (cocompact ℝ) (𝓝 1) := by
    simpa using h2.inv₀ (by norm_num)
  refine hinv.congr' ?_
  filter_upwards [habs.eventually_gt_atTop 0] with b hb
  have hnorm : ‖(a : ℂ) + (b : ℂ) * Complex.I‖ = Real.sqrt (a ^ 2 + b ^ 2) := by
    rw [Complex.norm_def, Complex.normSq_apply]
    simp [pow_two]
  rw [hnorm]
  have hsq : (a / |b|) ^ 2 + 1 = (a ^ 2 + b ^ 2) / |b| ^ 2 := by
    rw [div_pow, div_add_one (by positivity), sq_abs]
  rw [hsq, Real.sqrt_div (by positivity), Real.sqrt_sq hb.le, inv_div]

theorem OMA.solution : type_of% @OMA.S_mo_263428.main := by
  intro a c d hc
  set z : ℂ := (c : ℂ) + (d : ℂ) * Complex.I
  have habs : Tendsto (fun b : ℝ => |b|) (cocompact ℝ) atTop := tendsto_abs_cocompact
  have hlim_err : Tendsto (fun b : ℝ => (‖z‖ * Real.exp ‖z‖) / |b|) (cocompact ℝ) (𝓝 0) :=
    tendsto_const_nhds.div_atTop habs
  have hlim_series :
      Tendsto (fun b : ℝ =>
        ((a : ℂ) + (b : ℂ) * Complex.I) *
          (∑' n : ℕ, (-z) ^ n / ((n.factorial : ℂ) * (((a : ℂ) + (b : ℂ) * Complex.I) + n))))
        (cocompact ℝ) (𝓝 (Complex.exp (-z))) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hlim_err
    filter_upwards [habs.eventually_gt_atTop 0] with b hb
    exact series_error_bound a b (abs_pos.mp hb) z
  have hlim_norm_mul :
      Tendsto (fun b : ℝ =>
        ‖((a : ℂ) + (b : ℂ) * Complex.I) *
          (∑' n : ℕ, (-z) ^ n / ((n.factorial : ℂ) * (((a : ℂ) + (b : ℂ) * Complex.I) + n)))‖)
        (cocompact ℝ) (𝓝 (Real.exp (-c))) := by
    have hexp : ‖Complex.exp (-z)‖ = Real.exp (-c) := by
      rw [Complex.norm_exp]
      simp [z]
    rw [← hexp]
    exact hlim_series.norm
  have hlim_abs_mul :
      Tendsto (fun b : ℝ =>
        |b| * ‖∑' n : ℕ, (-z) ^ n / ((n.factorial : ℂ) * (((a : ℂ) + (b : ℂ) * Complex.I) + n))‖)
        (cocompact ℝ) (𝓝 (Real.exp (-c))) := by
    have hprod := (tendsto_abs_div_norm a).mul hlim_norm_mul
    rw [one_mul] at hprod
    refine hprod.congr' ?_
    filter_upwards [habs.eventually_gt_atTop 0] with b hb
    have hne : ‖(a : ℂ) + (b : ℂ) * Complex.I‖ ≠ 0 := by
      have hge : |b| ≤ ‖(a : ℂ) + (b : ℂ) * Complex.I‖ := by
        simpa using Complex.abs_im_le_norm ((a : ℂ) + (b : ℂ) * Complex.I)
      linarith
    rw [norm_mul]
    field_simp [hne]
  apply Asymptotics.isEquivalent_of_tendsto_one
  have hdiv : Tendsto
      (fun b : ℝ =>
        |b| * ‖∑' n : ℕ, (-z) ^ n / ((n.factorial : ℂ) * (((a : ℂ) + (b : ℂ) * Complex.I) + n))‖ /
          Real.exp (-c))
      (cocompact ℝ) (𝓝 1) := by
    simpa [div_self (Real.exp_pos (-c)).ne'] using hlim_abs_mul.div_const (Real.exp (-c))
  refine hdiv.congr' ?_
  filter_upwards [habs.eventually_gt_atTop 0] with b hb
  simp only [Pi.div_apply, lowerIncompleteGamma, norm_mul]
  rw [norm_cpow_formula a b c d hc]
  have h1 : 0 < (c ^ 2 + d ^ 2) ^ (a / 2) := Real.rpow_pos_of_pos (by positivity) _
  have h2 : 0 < Real.exp (-b * Real.arctan (d / c)) := Real.exp_pos _
  have h3 : 0 < Real.exp (-c) := Real.exp_pos _
  have hexp_split : Real.exp (-c - b * Real.arctan (d / c)) =
      Real.exp (-c) * Real.exp (-b * Real.arctan (d / c)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hexp_split]
  have hbne : |b| ≠ 0 := hb.ne'
  field_simp [h1.ne', h2.ne', h3.ne', hbne]
