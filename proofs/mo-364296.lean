import OMAStatements.S_mo_364296
import Mathlib

open MeasureTheory Filter Complex
open scoped FourierTransform

private lemma circle_smul (z : Circle) (w : ℂ) : z • w = (z : ℂ) * w := rfl

private lemma norm_circle_smul (z : Circle) (w : ℂ) : ‖z • w‖ = ‖w‖ := by
  rw [circle_smul, norm_mul, Circle.norm_coe, one_mul]

private lemma support_subset_Icc_of_hasCompactSupport {E : Type*} [Zero E]
    {f : ℝ → E} (hf : HasCompactSupport f) :
    ∃ R : ℝ, 0 < R ∧ ∀ x : ℝ, x ∉ Set.Icc (-R) R → f x = 0 := by
  obtain ⟨R, hR⟩ := hf.isCompact.isBounded.subset_closedBall (0 : ℝ)
  refine ⟨max R 1, by positivity, fun x hx => ?_⟩
  by_contra hfx
  have hx_mem : x ∈ tsupport f := subset_tsupport f hfx
  have hball := hR hx_mem
  rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_le] at hball
  apply hx
  exact ⟨by linarith [le_max_left R 1], by linarith [le_max_right R 1, le_max_left R 1]⟩

private lemma fourier_eq_intervalIntegral {f : ℝ → ℂ} {R : ℝ} (hR_pos : 0 < R)
    (hR : ∀ x : ℝ, x ∉ Set.Icc (-R) R → f x = 0) (ξ : ℝ) :
    𝓕 f ξ = ∫ x in (-(R + 1))..(R + 1), cexp (-2 * Real.pi * Complex.I * ξ * x) * f x := by
  let R' := R + 1
  have hR' : ∀ x : ℝ, x ∉ Set.Ioc (-R') R' → 𝐞 (-(x * ξ)) • f x = 0 := by
    intro x hx
    have hx_not_R : x ∉ Set.Icc (-R) R := by
      rintro ⟨h1, h2⟩
      exact hx ⟨by linarith, by linarith⟩
    rw [hR x hx_not_R, smul_zero]
  rw [Real.fourier_real_eq, ← setIntegral_eq_integral_of_forall_compl_eq_zero hR',
    ← intervalIntegral.integral_of_le (by linarith : -R' ≤ R')]
  congr 1 with x
  rw [circle_smul, Real.fourierChar_apply]
  congr 2
  push_cast
  ring

private lemma fourier_deriv_eq {f : ℝ → ℂ} (hc1 : ContDiff ℝ 1 f)
    (hf_supp : HasCompactSupport f) (ξ : ℝ) :
    (2 * Real.pi * Complex.I * ξ) * 𝓕 f ξ = 𝓕 (deriv f) ξ := by
  obtain ⟨R, hR_pos, hR⟩ := support_subset_Icc_of_hasCompactSupport hf_supp
  have hR_deriv : ∀ x : ℝ, x ∉ Set.Icc (-R) R → deriv f x = 0 := by
    intro x hx
    have hopen : IsOpen (Set.Icc (-R) R)ᶜ := isClosed_Icc.isOpen_compl
    have hev : f =ᶠ[nhds x] 0 := by
      filter_upwards [hopen.mem_nhds hx] with y hy
      exact hR y hy
    rw [hev.deriv_eq]
    simp
  rw [fourier_eq_intervalIntegral hR_pos hR ξ, fourier_eq_intervalIntegral hR_pos hR_deriv ξ]
  let R' := R + 1
  let c : ℂ := -2 * Real.pi * Complex.I * ξ
  let u : ℝ → ℂ := fun x => cexp (c * x)
  let u' : ℝ → ℂ := fun x => c * cexp (c * x)
  have hu : ∀ x ∈ Set.uIcc (-R') R', HasDerivAt u (u' x) x := by
    intro x _
    have hlin : HasDerivAt (fun t : ℝ => c * (t : ℂ)) c x := by
      simpa using (hasDerivAt_id x).ofReal_comp.const_mul c
    simpa [u, u', mul_comm] using hlin.cexp
  have hv : ∀ x ∈ Set.uIcc (-R') R', HasDerivAt f (deriv f x) x := fun x _ =>
    (hc1.differentiable one_ne_zero x).hasDerivAt
  have hu'_cont : Continuous u' := by
    unfold u'
    fun_prop
  have hdf_cont : Continuous (deriv f) := hc1.continuous_deriv le_rfl
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv
    (hu'_cont.intervalIntegrable (-R') R') (hdf_cont.intervalIntegrable (-R') R')
  have hf_neg : f (-R') = 0 := hR (-R') (fun h => by linarith [h.1])
  have hf_pos : f R' = 0 := hR R' (fun h => by linarith [h.2])
  have h_eq : (∫ x in (-R')..R', cexp (-2 * Real.pi * Complex.I * ξ * x) * deriv f x) =
      ∫ x in (-R')..R', u x * deriv f x := rfl
  rw [h_eq, hibp, hf_pos, hf_neg, mul_zero, mul_zero, sub_self, zero_sub]
  have h_eq2 : (∫ x in (-R')..R', u' x * f x) =
      c * ∫ x in (-R')..R', cexp (-2 * Real.pi * Complex.I * ξ * x) * f x := by
    rw [← intervalIntegral.integral_const_mul]
    congr 1 with x
    simp [u', c, mul_assoc]
  rw [h_eq2]
  simp only [c, R']
  ring

private lemma intervalIntegral_add_steps {φ : ℝ → ℝ} (hφ : Continuous φ) (a h : ℝ) :
    ∀ n : ℕ, ∫ x in a..(a + n * h), φ x =
      ∑ k ∈ Finset.range n, ∫ t in (0 : ℝ)..h, φ (a + t + k * h)
  | 0 => by simp
  | n + 1 => by
    have ih := intervalIntegral_add_steps hφ a h n
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (hφ.intervalIntegrable a (a + n * h) (μ := volume))
      (hφ.intervalIntegrable (a + n * h) (a + ↑(n + 1) * h) (μ := volume))
    rw [← hsplit, ih, Finset.sum_range_succ]
    congr 1
    have hshift := intervalIntegral.integral_comp_add_left φ (a + n * h) (a := 0) (b := h)
    rw [add_zero, show a + ↑n * h + h = a + ↑(n + 1) * h by push_cast; ring] at hshift
    rw [← hshift]
    congr 1 with t
    rw [show a + ↑n * h + t = a + t + ↑n * h by ring]

private lemma fourier_bv_bound {g : ℝ → ℂ} (hg_cont : Continuous g)
    (hg_supp : HasCompactSupport g) (hg_bv : BoundedVariationOn g Set.univ)
    {ξ : ℝ} (hξ : ξ ≠ 0) :
    ‖𝓕 g ξ‖ ≤ (eVariationOn g Set.univ).toReal / (4 * |ξ|) := by
  let h : ℝ := 1 / (2 * |ξ|)
  have hh_pos : 0 < h := by positivity
  have hexp_shift : ∀ x : ℝ, ↑(𝐞 (-((x + h) * ξ))) = - (↑(𝐞 (-(x * ξ))) : ℂ) := by
    intro x
    rw [Real.fourierChar_apply, Real.fourierChar_apply]
    have hpi : -(2 * Real.pi * ((x + h) * ξ)) = -(2 * Real.pi * (x * ξ)) - (2 * Real.pi * h * ξ) := by
      ring
    have hstep : 2 * Real.pi * h * ξ = Real.pi ∨ 2 * Real.pi * h * ξ = -Real.pi := by
      rcases lt_or_gt_of_ne hξ with hlt | hgt
      · right
        rw [show h = 1 / (2 * (-ξ)) by simp [h, abs_of_neg hlt]]
        field_simp
      · left
        rw [show h = 1 / (2 * ξ) by simp [h, abs_of_pos hgt]]
        field_simp
    rcases hstep with hp | hn
    · rw [show (2 * Real.pi * -((x + h) * ξ)) = 2 * Real.pi * -(x * ξ) - Real.pi by linarith [hpi, hp]]
      rw [show (↑(2 * Real.pi * -(x * ξ) - Real.pi) * Complex.I : ℂ) =
          ↑(2 * Real.pi * -(x * ξ)) * Complex.I + -(Real.pi * Complex.I) by push_cast; ring]
      rw [Complex.exp_add, Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one, mul_neg_one]
    · rw [show (2 * Real.pi * -((x + h) * ξ)) = 2 * Real.pi * -(x * ξ) + Real.pi by linarith [hpi, hn]]
      rw [show (↑(2 * Real.pi * -(x * ξ) + Real.pi) * Complex.I : ℂ) =
          ↑(2 * Real.pi * -(x * ξ)) * Complex.I + Real.pi * Complex.I by push_cast; ring]
      rw [Complex.exp_add, Complex.exp_pi_mul_I, mul_neg_one]
  have hg_int : Integrable g volume := hg_cont.integrable_of_hasCompactSupport hg_supp
  have h1_int : Integrable (fun x : ℝ => 𝐞 (-(x * ξ)) • g x) volume := by
    have : (fun x : ℝ => 𝐞 (-(x * ξ)) • g x) =
        fun x => (cexp (↑(2 * Real.pi * -(x * ξ)) * Complex.I)) * g x := by
      ext x
      rw [circle_smul, Real.fourierChar_apply]
    rw [this]
    refine Integrable.mono' hg_int.norm (Continuous.aestronglyMeasurable (by fun_prop)) ?_
    filter_upwards with x
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  have h2_int : Integrable (fun x : ℝ => 𝐞 (-(x * ξ)) • g (x + h)) volume := by
    have := h1_int.comp_add_right h
    have h_eq : (fun x : ℝ => 𝐞 (-(x * ξ)) • g (x + h)) =
        fun x => - (𝐞 (-((x + h) * ξ)) • g (x + h)) := by
      ext x
      rw [circle_smul, circle_smul, hexp_shift x, neg_mul, neg_neg]
    rw [h_eq]
    exact this.neg
  have h_shift_eq : 𝓕 g ξ = - ∫ x : ℝ, 𝐞 (-(x * ξ)) • g (x + h) := by
    rw [Real.fourier_real_eq, ← integral_add_right_eq_self (fun x => 𝐞 (-(x * ξ)) • g x) h,
      ← integral_neg]
    congr 1 with x
    rw [circle_smul, circle_smul, hexp_shift x, neg_mul]
  have h_two : (2 : ℂ) * 𝓕 g ξ = ∫ x : ℝ, 𝐞 (-(x * ξ)) • (g x - g (x + h)) := by
    have h_add : 𝓕 g ξ + 𝓕 g ξ =
        (∫ x : ℝ, 𝐞 (-(x * ξ)) • g x) - ∫ x : ℝ, 𝐞 (-(x * ξ)) • g (x + h) := by
      nth_rw 1 [Real.fourier_real_eq]
      nth_rw 1 [h_shift_eq]
      ring
    rw [show (2 : ℂ) * 𝓕 g ξ = 𝓕 g ξ + 𝓕 g ξ by ring, h_add, ← integral_sub h1_int h2_int]
    congr 1 with x
    rw [smul_sub]
  have h_norm_le : 2 * ‖𝓕 g ξ‖ ≤ ∫ x : ℝ, ‖g x - g (x + h)‖ := by
    calc 2 * ‖𝓕 g ξ‖ = ‖(2 : ℂ) * 𝓕 g ξ‖ := by rw [norm_mul, Complex.norm_ofNat]
      _ = ‖∫ x : ℝ, 𝐞 (-(x * ξ)) • (g x - g (x + h))‖ := by rw [h_two]
      _ ≤ ∫ x : ℝ, ‖𝐞 (-(x * ξ)) • (g x - g (x + h))‖ := norm_integral_le_integral_norm _
      _ = ∫ x : ℝ, ‖g x - g (x + h)‖ := by
        congr 1 with x
        exact norm_circle_smul _ _
  obtain ⟨R, hR_pos, hR⟩ := support_subset_Icc_of_hasCompactSupport hg_supp
  let a : ℝ := -R - h - 1
  obtain ⟨N, hN⟩ := exists_nat_gt ((2 * R + 2 * h + 2) / h)
  have hNh : 2 * R + 2 * h + 2 < N * h := (div_lt_iff₀ hh_pos).1 hN
  have h_out : ∀ x : ℝ, x ∉ Set.Ioc a (a + N * h) → ‖g x - g (x + h)‖ = 0 := by
    intro x hx
    have hboth : x ∉ Set.Icc (-R) R ∧ x + h ∉ Set.Icc (-R) R := by
      rcases not_and_or.1 hx with hle | hgt
      · have hxle : x ≤ a := not_lt.1 hle
        exact ⟨fun hh => by linarith [hh.1], fun hh => by linarith [hh.1]⟩
      · have hxgt : a + N * h < x := not_le.1 hgt
        exact ⟨fun hh => by linarith [hh.2], fun hh => by linarith [hh.2]⟩
    rw [hR x hboth.1, hR (x + h) hboth.2, sub_zero, norm_zero]
  have h_int_eq : (∫ x : ℝ, ‖g x - g (x + h)‖) =
      ∫ x in a..(a + N * h), ‖g x - g (x + h)‖ := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero h_out,
      ← intervalIntegral.integral_of_le (by linarith [mul_nonneg (Nat.cast_nonneg N) hh_pos.le] : a ≤ a + N * h)]
  have hφ_cont : Continuous (fun x : ℝ => ‖g x - g (x + h)‖) := by fun_prop
  have h_sum_eq : (∫ x in a..(a + N * h), ‖g x - g (x + h)‖) =
      ∫ t in (0 : ℝ)..h, ∑ k ∈ Finset.range N, ‖g (a + t + k * h) - g (a + t + ((k : ℝ) + 1) * h)‖ := by
    calc (∫ x in a..(a + N * h), ‖g x - g (x + h)‖)
        = ∑ k ∈ Finset.range N, ∫ t in (0 : ℝ)..h, ‖g (a + t + k * h) - g (a + t + ((k : ℝ) + 1) * h)‖ := by
          rw [intervalIntegral_add_steps hφ_cont a h N]
          congr 1 with k
          congr 1 with t
          rw [show a + t + ↑k * h + h = a + t + (↑k + 1) * h by ring]
      _ = ∫ t in (0 : ℝ)..h, ∑ k ∈ Finset.range N, ‖g (a + t + k * h) - g (a + t + ((k : ℝ) + 1) * h)‖ := by
          refine (intervalIntegral.integral_finsetSum (fun k _ => ?_)).symm
          exact (Continuous.intervalIntegrable (by fun_prop) 0 h (μ := volume))
  have h_bv_le : ∀ t : ℝ,
      (∑ k ∈ Finset.range N, ‖g (a + t + k * h) - g (a + t + ((k : ℝ) + 1) * h)‖) ≤
        (eVariationOn g Set.univ).toReal := by
    intro t
    let u : ℕ → ℝ := fun k => a + t + k * h
    have hu_mono : Monotone u := by
      intro i j hij
      dsimp [u]
      gcongr
    have hsum_e : ∑ k ∈ Finset.range N, edist (g (u (k + 1))) (g (u k)) ≤
        eVariationOn g Set.univ :=
      eVariationOn.sum_le hu_mono (fun _ => Set.mem_univ _)
    have hsum_real : (∑ k ∈ Finset.range N, ‖g (a + t + k * h) - g (a + t + ((k : ℝ) + 1) * h)‖) =
        (∑ k ∈ Finset.range N, edist (g (u (k + 1))) (g (u k))).toReal := by
      rw [ENNReal.toReal_sum (fun k _ => edist_ne_top _ _)]
      congr 1 with k
      rw [edist_dist, ENNReal.toReal_ofReal dist_nonneg, dist_comm, Complex.dist_eq]
      simp [u, add_mul]
    rw [hsum_real]
    exact ENNReal.toReal_mono hg_bv hsum_e
  have h_int_bound : (∫ t in (0 : ℝ)..h,
      ∑ k ∈ Finset.range N, ‖g (a + t + k * h) - g (a + t + ((k : ℝ) + 1) * h)‖) ≤
      h * (eVariationOn g Set.univ).toReal := by
    have hcont_sum : Continuous (fun t : ℝ =>
        ∑ k ∈ Finset.range N, ‖g (a + t + k * h) - g (a + t + ((k : ℝ) + 1) * h)‖) := by fun_prop
    calc (∫ t in (0 : ℝ)..h,
          ∑ k ∈ Finset.range N, ‖g (a + t + k * h) - g (a + t + ((k : ℝ) + 1) * h)‖)
        ≤ ∫ _t in (0 : ℝ)..h, (eVariationOn g Set.univ).toReal :=
          intervalIntegral.integral_mono_on hh_pos.le (hcont_sum.intervalIntegrable 0 h)
            (intervalIntegrable_const) (fun t _ => h_bv_le t)
      _ = h * (eVariationOn g Set.univ).toReal := by
          simp [intervalIntegral.integral_const, smul_eq_mul]
  have h_final : 2 * ‖𝓕 g ξ‖ ≤ h * (eVariationOn g Set.univ).toReal :=
    h_norm_le.trans (by rw [h_int_eq, h_sum_eq]; exact h_int_bound)
  calc ‖𝓕 g ξ‖ ≤ (h * (eVariationOn g Set.univ).toReal) / 2 := by linarith
    _ = (eVariationOn g Set.univ).toReal / (4 * |ξ|) := by
        dsimp [h]
        ring

theorem OMA.solution : type_of% @OMA.S_mo_364296.main := by
  intro f _ hf_supp hc1 hbv
  have hf_cont : Continuous f := hc1.continuous
  have hdf_cont : Continuous (deriv f) := hc1.continuous_deriv le_rfl
  have hf_int : Integrable f volume := hf_cont.integrable_of_hasCompactSupport hf_supp
  have hdf_int : Integrable (deriv f) volume :=
    hdf_cont.integrable_of_hasCompactSupport hf_supp.deriv
  refine ⟨hdf_int, ?_⟩
  have hcont_four : Continuous (𝓕 f) := by
    have h_eq : (𝓕 f) = VectorFourier.fourierIntegral Real.fourierChar volume
        (LinearMap.mul ℝ ℝ) f := by
      ext ξ
      rw [Real.fourier_real_eq]
      rfl
    rw [h_eq]
    exact VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar continuous_mul hf_int
  let C0 : ℝ := ∫ x : ℝ, ‖f x‖
  let V : ℝ := (eVariationOn (deriv f) Set.univ).toReal
  let C1 : ℝ := V / (8 * Real.pi)
  have hC0_nonneg : 0 ≤ C0 := integral_nonneg (fun _ => norm_nonneg _)
  have hC1_nonneg : 0 ≤ C1 := by
    dsimp [C1, V]
    positivity
  have hbound : ∀ ξ : ℝ, ‖𝓕 f ξ‖ ≤ (2 * C0 + 2 * C1) * (1 + ξ ^ 2)⁻¹ := by
    intro ξ
    have hpos : 0 < 1 + ξ ^ 2 := by positivity
    by_cases hξ : |ξ| < 1
    · have hnorm : ‖𝓕 f ξ‖ ≤ C0 := by
        rw [Real.fourier_real_eq]
        refine (norm_integral_le_integral_norm _).trans_eq ?_
        congr 1 with x
        exact norm_circle_smul _ _
      have hsq : 1 + ξ ^ 2 ≤ 2 := by
        have h1 : ξ ^ 2 ≤ 1 := by
          rw [← sq_abs]
          nlinarith [abs_nonneg ξ]
        linarith
      calc ‖𝓕 f ξ‖ ≤ C0 := hnorm
        _ = (2 * C0) * (1 / 2) := by ring
        _ ≤ (2 * C0) * (1 + ξ ^ 2)⁻¹ := by
          gcongr
          rw [one_div]
          exact inv_anti₀ hpos hsq
        _ ≤ (2 * C0 + 2 * C1) * (1 + ξ ^ 2)⁻¹ := by
          gcongr
          linarith
    · have hξ_ge : 1 ≤ |ξ| := not_lt.1 hξ
      have hξ_ne : ξ ≠ 0 := by
        intro h0
        simp [h0] at hξ_ge
        linarith
      have hderiv := fourier_deriv_eq hc1 hf_supp ξ
      have hbv_bd := fourier_bv_bound hdf_cont hf_supp.deriv hbv hξ_ne
      have hnorm_deriv : 2 * Real.pi * |ξ| * ‖𝓕 f ξ‖ = ‖𝓕 (deriv f) ξ‖ := by
        rw [← hderiv]
        simp only [norm_mul, Complex.norm_ofNat, Complex.norm_real,
          Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one, Real.norm_eq_abs]
      have hnorm1 : ‖𝓕 f ξ‖ ≤ C1 / |ξ| ^ 2 := by
        have h2pi_pos : 0 < 2 * Real.pi * |ξ| := by positivity
        calc ‖𝓕 f ξ‖ = ‖𝓕 (deriv f) ξ‖ / (2 * Real.pi * |ξ|) := by
              rw [← hnorm_deriv]; field_simp
          _ ≤ (V / (4 * |ξ|)) / (2 * Real.pi * |ξ|) := by gcongr
          _ = C1 / |ξ| ^ 2 := by dsimp [C1]; ring
      have hsq : 1 + ξ ^ 2 ≤ 2 * ξ ^ 2 := by
        have h1 : 1 ≤ ξ ^ 2 := by
          rw [← sq_abs]
          nlinarith [abs_nonneg ξ]
        linarith
      calc ‖𝓕 f ξ‖ ≤ C1 / |ξ| ^ 2 := hnorm1
        _ = (2 * C1) * (2 * ξ ^ 2)⁻¹ := by rw [sq_abs]; ring
        _ ≤ (2 * C1) * (1 + ξ ^ 2)⁻¹ := by
          gcongr
        _ ≤ (2 * C0 + 2 * C1) * (1 + ξ ^ 2)⁻¹ :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  exact (integrable_inv_one_add_sq.const_mul (2 * C0 + 2 * C1)).mono'
    hcont_four.aestronglyMeasurable (Eventually.of_forall hbound)
