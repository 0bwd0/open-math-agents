import OMAStatements.S_mo_509987
import Mathlib

open UpperHalfPlane ModularForm Filter Topology

private lemma multipliable_one_sub_eta_q (z : ℍ) :
    Multipliable (fun n : ℕ => 1 - eta_q n z) := by
  have hq : ‖Complex.exp (2 * Real.pi * Complex.I * z)‖ < 1 := by
    simpa [Function.Periodic.qParam] using UpperHalfPlane.norm_qParam_lt_one 1 z
  simpa [eta_q_eq_pow] using multipliable_one_sub_pow hq

private lemma norm_discriminant_eq_norm_eta_pow (z : ℍ) :
    ‖ModularForm.discriminant z‖ = ‖ModularForm.eta z‖ ^ 24 := by
  have hm := multipliable_one_sub_eta_q z
  have hΔ : ModularForm.discriminant z =
      Function.Periodic.qParam 1 z * (∏' n, (1 - eta_q n z)) ^ 24 := by
    rw [discriminant_eq_q_prod, hm.tprod_pow 24]
  have hη : ModularForm.eta z =
      Function.Periodic.qParam 24 z * ∏' n, (1 - eta_q n z) := rfl
  rw [hΔ, hη, norm_mul, norm_mul, mul_pow, norm_pow,
    Function.Periodic.norm_qParam, Function.Periodic.norm_qParam]
  congr 1
  rw [← Real.exp_nat_mul]
  congr 1
  ring

private lemma norm_discriminant_smul (g : Matrix.SpecialLinearGroup (Fin 2) ℤ) (z : ℍ) :
    ‖ModularForm.discriminant z‖ =
      ((g • z).im / z.im) ^ 6 * ‖ModularForm.discriminant (g • z)‖ := by
  have htr : ModularForm.discriminant (g • z) =
      (UpperHalfPlane.denom g z) ^ (12 : ℤ) * ModularForm.discriminant z := by
    have hg : Matrix.SpecialLinearGroup.mapGL ℝ g ∈ (Matrix.SpecialLinearGroup.mapGL ℝ).range :=
      ⟨g, rfl⟩
    have h := SlashInvariantForm.slash_action_eqn'' CuspForm.discriminant hg z
    change ModularForm.discriminant _ = _ * ModularForm.discriminant _ at h
    exact h
  have hnorm : ‖ModularForm.discriminant (g • z)‖ =
      ‖UpperHalfPlane.denom g z‖ ^ 12 * ‖ModularForm.discriminant z‖ := by
    rw [htr, norm_mul, norm_zpow]
    norm_cast
  have him : (g • z).im = z.im / ‖UpperHalfPlane.denom g z‖ ^ 2 := by
    rw [ModularGroup.im_smul_eq_div_normSq, Complex.normSq_eq_norm_sq]
  have hden_ne : ‖UpperHalfPlane.denom g z‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (UpperHalfPlane.denom_ne_zero g z)
  have hz_pos : 0 < z.im := z.im_pos
  have hratio : (g • z).im / z.im = (‖UpperHalfPlane.denom g z‖ ^ 2)⁻¹ := by
    rw [him, div_div, mul_comm, ← div_div, div_self hz_pos.ne', one_div]
  rw [hratio, hnorm, inv_pow, ← pow_mul]
  have h12 : (‖UpperHalfPlane.denom g z‖ ^ (2 * 6)) ≠ 0 := pow_ne_zero _ hden_ne
  rw [← mul_assoc, inv_mul_cancel₀ h12, one_mul]

private lemma im_smul_le_inv_im (g : Matrix.SpecialLinearGroup (Fin 2) ℤ) (z : ℍ)
    (hz : z.im ≤ 1) : (g • z).im ≤ 1 / z.im := by
  rw [ModularGroup.im_smul_eq_div_normSq]
  have hz_pos : 0 < z.im := z.im_pos
  have hden : UpperHalfPlane.denom g z = (g 1 0 : ℂ) * z + (g 1 1 : ℂ) := by
    simp [UpperHalfPlane.denom]
  have hnsq : Complex.normSq (UpperHalfPlane.denom g z) =
      ((g 1 0 : ℝ) * z.re + (g 1 1 : ℝ)) ^ 2 + ((g 1 0 : ℝ) * z.im) ^ 2 := by
    rw [hden, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.mul_re, Complex.intCast_re, Complex.intCast_im,
      zero_mul, sub_zero, Complex.add_im, Complex.mul_im, UpperHalfPlane.coe_re,
      UpperHalfPlane.coe_im]
    ring
  by_cases hc : g 1 0 = 0
  · have hdet : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
      rw [← Matrix.det_fin_two]
      exact g.prop
    rw [hc, mul_zero, sub_zero] at hdet
    have hd_ne : g 1 1 ≠ 0 := by
      intro hd
      rw [hd, mul_zero] at hdet
      omega
    have hd_sq : (1 : ℝ) ≤ (g 1 1 : ℝ) ^ 2 := by
      have : (1 : ℤ) ≤ g 1 1 ^ 2 := by
        rcases lt_or_gt_of_ne hd_ne with h | h <;> nlinarith
      exact_mod_cast this
    have hnsq_ge : 1 ≤ Complex.normSq (UpperHalfPlane.denom g z) := by
      rw [hnsq, hc]
      simpa using hd_sq
    have h1 : z.im / Complex.normSq (UpperHalfPlane.denom g z) ≤ z.im :=
      div_le_self hz_pos.le hnsq_ge
    have h2 : z.im ≤ 1 / z.im := by
      rw [le_div_iff₀ hz_pos]
      nlinarith
    linarith
  · have hc_sq : (1 : ℝ) ≤ (g 1 0 : ℝ) ^ 2 := by
      have : (1 : ℤ) ≤ g 1 0 ^ 2 := by
        rcases lt_or_gt_of_ne hc with h | h <;> nlinarith
      exact_mod_cast this
    have hnsq_ge : z.im ^ 2 ≤ Complex.normSq (UpperHalfPlane.denom g z) := by
      rw [hnsq]
      nlinarith [sq_nonneg ((g 1 0 : ℝ) * z.re + (g 1 1 : ℝ)), sq_nonneg z.im]
    calc z.im / Complex.normSq (UpperHalfPlane.denom g z)
        ≤ z.im / z.im ^ 2 := div_le_div_of_nonneg_left hz_pos.le (sq_pos_of_pos hz_pos) hnsq_ge
      _ = 1 / z.im := by field_simp

private lemma one_sub_sum_le_prod_one_sub {a : ℕ → ℝ} (ha : ∀ k, 0 ≤ a k ∧ a k ≤ 1) (N : ℕ) :
    1 - ∑ k ∈ Finset.range N, a k ≤ ∏ k ∈ Finset.range N, (1 - a k) := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.prod_range_succ]
    have h1 : 0 ≤ 1 - a n := by linarith [(ha n).2]
    have h2 : 0 ≤ a n := (ha n).1
    have hsum : 0 ≤ ∑ k ∈ Finset.range n, a k :=
      Finset.sum_nonneg (fun k _ => (ha k).1)
    nlinarith

private lemma half_le_norm_tprod_one_sub_eta_q (w : ℍ) (hw : 1 / 2 ≤ w.im) :
    (1 / 2 : ℝ) ≤ ‖∏' n : ℕ, (1 - eta_q n w)‖ := by
  set r : ℝ := Real.exp (-Real.pi)
  have hr_pos : 0 < r := Real.exp_pos _
  have hr_lt : r < 1 / 4 := by
    have hpi : 4 < Real.exp Real.pi := by
      have h1 := Real.add_one_le_exp Real.pi
      have h2 := Real.pi_gt_three
      linarith
    rw [show r = (Real.exp Real.pi)⁻¹ from Real.exp_neg Real.pi]
    rw [inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]
    linarith
  have hterm : ∀ k : ℕ, 1 - r ^ (k + 1) ≤ ‖1 - eta_q k w‖ := by
    intro k
    have hq : ‖eta_q k w‖ ≤ r ^ (k + 1) := by
      rw [eta_q_eq_pow, norm_pow]
      have h1 : ‖Complex.exp (2 * Real.pi * Complex.I * w)‖ ≤ r := by
        simpa [Function.Periodic.qParam, r] using
          Function.Periodic.norm_qParam_le_of_one_half_le_im hw
      exact pow_le_pow_left₀ (norm_nonneg _) h1 (k + 1)
    have htri : 1 - ‖eta_q k w‖ ≤ ‖1 - eta_q k w‖ := by
      have := norm_sub_norm_le (1 : ℂ) (eta_q k w)
      simpa using this
    linarith
  have hfin : ∀ N : ℕ, (1 / 2 : ℝ) ≤ ‖∏ k ∈ Finset.range N, (1 - eta_q k w)‖ := by
    intro N
    rw [norm_prod]
    have ha : ∀ k, 0 ≤ r ^ (k + 1) ∧ r ^ (k + 1) ≤ 1 := fun k =>
      ⟨pow_nonneg hr_pos.le _, pow_le_one₀ hr_pos.le (by linarith)⟩
    have hprod : ∏ k ∈ Finset.range N, (1 - r ^ (k + 1)) ≤
        ∏ k ∈ Finset.range N, ‖1 - eta_q k w‖ :=
      Finset.prod_le_prod (fun k _ => by linarith [(ha k).2]) (fun k _ => hterm k)
    have hweier := one_sub_sum_le_prod_one_sub ha N
    have hsum : ∑ k ∈ Finset.range N, r ^ (k + 1) ≤ 1 / 2 := by
      have hgeom : ∑ k ∈ Finset.range N, r ^ (k + 1) = r * ∑ k ∈ Finset.range N, r ^ k := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun k _ => by ring)
      rw [hgeom, geom_sum_eq (by linarith : r ≠ 1)]
      have h1 : 0 ≤ r ^ N := pow_nonneg hr_pos.le N
      have h2 : (r ^ N - 1) / (r - 1) = (1 - r ^ N) / (1 - r) := by
        rw [← neg_div_neg_eq]; ring_nf
      rw [h2]
      have h3 : (1 - r ^ N) / (1 - r) ≤ 1 / (1 - r) :=
        div_le_div_of_nonneg_right (by linarith) (by linarith)
      have h4 : r * (1 / (1 - r)) ≤ 1 / 2 := by
        rw [mul_one_div, div_le_iff₀ (by linarith : 0 < 1 - r)]
        linarith
      nlinarith
    linarith
  have htend : Tendsto (fun N : ℕ => ‖∏ k ∈ Finset.range N, (1 - eta_q k w)‖)
      atTop (nhds ‖∏' n : ℕ, (1 - eta_q n w)‖) :=
    ((multipliable_one_sub_eta_q w).hasProd.tendsto_prod_nat).norm
  exact ge_of_tendsto htend (Eventually.of_forall hfin)

private lemma pow_six_mul_exp_mono {u s : ℝ} (hu : 1 ≤ u) (hus : u ≤ s) :
    s ^ 6 * Real.exp (-2 * Real.pi * s) ≤ u ^ 6 * Real.exp (-2 * Real.pi * u) := by
  have hu_pos : 0 < u := by linarith
  have h1 : s / u ≤ Real.exp (Real.pi / 3 * (s - u)) := by
    have hsub : 0 ≤ s - u := by linarith
    have hpi : 1 ≤ Real.pi / 3 := by linarith [Real.pi_gt_three]
    calc s / u = 1 + (s - u) / u := by field_simp; ring
      _ ≤ 1 + (s - u) := by
          gcongr
          exact div_le_self hsub hu
      _ ≤ Real.exp (s - u) := by linarith [Real.add_one_le_exp (s - u)]
      _ ≤ Real.exp (Real.pi / 3 * (s - u)) :=
          Real.exp_le_exp.mpr (by nlinarith)
  have h6 : (s / u) ^ 6 ≤ Real.exp (2 * Real.pi * (s - u)) := by
    calc (s / u) ^ 6 ≤ (Real.exp (Real.pi / 3 * (s - u))) ^ 6 :=
          pow_le_pow_left₀ (div_nonneg (by linarith) hu_pos.le) h1 6
      _ = Real.exp (2 * Real.pi * (s - u)) := by
          rw [← Real.exp_nat_mul]
          congr 1
          ring
  rw [div_pow, div_le_iff₀ (pow_pos hu_pos 6)] at h6
  have hexp : Real.exp (2 * Real.pi * (s - u)) * Real.exp (-2 * Real.pi * s) =
      Real.exp (-2 * Real.pi * u) := by
    rw [← Real.exp_add]
    congr 1
    ring
  calc s ^ 6 * Real.exp (-2 * Real.pi * s)
      ≤ (Real.exp (2 * Real.pi * (s - u)) * u ^ 6) * Real.exp (-2 * Real.pi * s) :=
        mul_le_mul_of_nonneg_right h6 (Real.exp_pos _).le
    _ = u ^ 6 * (Real.exp (2 * Real.pi * (s - u)) * Real.exp (-2 * Real.pi * s)) := by ring
    _ = u ^ 6 * Real.exp (-2 * Real.pi * u) := by rw [hexp]

private lemma pow_six_mul_exp_bound {t s : ℝ} (ht : 1 / 2 ≤ t) (hts : t ≤ s) (hs : 1 ≤ s) :
    (1 / 2 : ℝ) ^ 6 * s ^ 6 * Real.exp (-2 * Real.pi * s) ≤
      t ^ 6 * Real.exp (-2 * Real.pi * t) := by
  by_cases ht1 : 1 ≤ t
  · have h := pow_six_mul_exp_mono ht1 hts
    have hpos : 0 ≤ s ^ 6 * Real.exp (-2 * Real.pi * s) :=
      mul_nonneg (pow_nonneg (by linarith) 6) (Real.exp_pos _).le
    calc (1 / 2 : ℝ) ^ 6 * s ^ 6 * Real.exp (-2 * Real.pi * s)
        = (1 / 2 : ℝ) ^ 6 * (s ^ 6 * Real.exp (-2 * Real.pi * s)) := by ring
      _ ≤ 1 * (s ^ 6 * Real.exp (-2 * Real.pi * s)) :=
          mul_le_mul_of_nonneg_right (by norm_num) hpos
      _ ≤ t ^ 6 * Real.exp (-2 * Real.pi * t) := by linarith
  · push Not at ht1
    have h1 := pow_six_mul_exp_mono (le_refl (1 : ℝ)) hs
    have h2 : (1 / 2 : ℝ) ^ 6 * Real.exp (-2 * Real.pi * 1) ≤
        t ^ 6 * Real.exp (-2 * Real.pi * t) := by
      have hp : (1 / 2 : ℝ) ^ 6 ≤ t ^ 6 := pow_le_pow_left₀ (by norm_num) ht 6
      have he : Real.exp (-2 * Real.pi * 1) ≤ Real.exp (-2 * Real.pi * t) :=
        Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos])
      exact mul_le_mul hp he (Real.exp_pos _).le (pow_nonneg (by linarith) 6)
    calc (1 / 2 : ℝ) ^ 6 * s ^ 6 * Real.exp (-2 * Real.pi * s)
        = (1 / 2 : ℝ) ^ 6 * (s ^ 6 * Real.exp (-2 * Real.pi * s)) := by ring
      _ ≤ (1 / 2 : ℝ) ^ 6 * (1 ^ 6 * Real.exp (-2 * Real.pi * 1)) :=
          mul_le_mul_of_nonneg_left h1 (by norm_num)
      _ = (1 / 2 : ℝ) ^ 6 * Real.exp (-2 * Real.pi * 1) := by ring
      _ ≤ t ^ 6 * Real.exp (-2 * Real.pi * t) := h2

theorem OMA.solution : type_of% @OMA.S_mo_509987.main := by
  constructor
  · refine ⟨1 / 4, by norm_num, ?_⟩
    intro z hz
    obtain ⟨g, hg⟩ := ModularGroup.exists_smul_mem_fd z
    set w : ℍ := g • z
    have hw_im : 1 / 2 ≤ w.im := by
      have h3 := ModularGroup.three_le_four_mul_im_sq_of_mem_fd hg
      nlinarith [w.im_pos]
    have hw_le : w.im ≤ 1 / z.im := im_smul_le_inv_im g z hz
    have hz_pos : 0 < z.im := z.im_pos
    have hs : 1 ≤ 1 / z.im := by
      rw [le_div_iff₀ hz_pos]
      linarith
    have hΔw : (1 / 2 : ℝ) ^ 24 * Real.exp (-2 * Real.pi * w.im) ≤
        ‖ModularForm.discriminant w‖ := by
      have hm := multipliable_one_sub_eta_q w
      rw [discriminant_eq_q_prod, hm.tprod_pow 24, norm_mul, norm_pow,
        Function.Periodic.norm_qParam]
      simp only [div_one]
      have hhalf := half_le_norm_tprod_one_sub_eta_q w hw_im
      have hpow : (1 / 2 : ℝ) ^ 24 ≤ ‖∏' n, (1 - eta_q n w)‖ ^ 24 :=
        pow_le_pow_left₀ (by norm_num) hhalf 24
      calc (1 / 2 : ℝ) ^ 24 * Real.exp (-2 * Real.pi * w.im)
          = Real.exp (-2 * Real.pi * w.im) * (1 / 2 : ℝ) ^ 24 := by ring
        _ ≤ Real.exp (-2 * Real.pi * w.im) * ‖∏' n, (1 - eta_q n w)‖ ^ 24 :=
            mul_le_mul_of_nonneg_left hpow (Real.exp_pos _).le
    have hmain24 :
        ((1 / 4 : ℝ) * z.im ^ (-(1 : ℝ) / 2) * Real.exp (-Real.pi / (12 * z.im))) ^ 24 ≤
          ‖ModularForm.eta z‖ ^ 24 := by
      rw [← norm_discriminant_eq_norm_eta_pow, norm_discriminant_smul g z]
      have hlhs :
          ((1 / 4 : ℝ) * z.im ^ (-(1 : ℝ) / 2) * Real.exp (-Real.pi / (12 * z.im))) ^ 24 =
            (1 / 4 : ℝ) ^ 24 * (1 / z.im) ^ 12 * Real.exp (-2 * Real.pi * (1 / z.im)) := by
        rw [mul_pow, mul_pow, ← Real.rpow_natCast (z.im ^ (-(1 : ℝ) / 2)) 24,
          ← Real.rpow_mul hz_pos.le, ← Real.exp_nat_mul]
        have h1 : (-(1 : ℝ) / 2) * (24 : ℕ) = (-12 : ℝ) := by norm_num
        rw [h1, show (-12 : ℝ) = ((-12 : ℤ) : ℝ) by norm_num, Real.rpow_intCast,
          zpow_neg, show (12 : ℤ) = ((12 : ℕ) : ℤ) by rfl, zpow_natCast, one_div, inv_pow]
        congr 1
        congr 1
        field_simp
        ring
      rw [hlhs]
      have hc : (1 / 4 : ℝ) ^ 24 ≤ (1 / 2 : ℝ) ^ 24 * (1 / 2 : ℝ) ^ 6 := by norm_num
      have hstep1 :
          (1 / 4 : ℝ) ^ 24 * (1 / z.im) ^ 12 * Real.exp (-2 * Real.pi * (1 / z.im)) ≤
            (1 / 2 : ℝ) ^ 24 * (1 / z.im) ^ 6 *
              ((1 / 2 : ℝ) ^ 6 * (1 / z.im) ^ 6 * Real.exp (-2 * Real.pi * (1 / z.im))) := by
        have hpos : 0 ≤ (1 / z.im) ^ 12 * Real.exp (-2 * Real.pi * (1 / z.im)) :=
          mul_nonneg (pow_nonneg (by positivity) 12) (Real.exp_pos _).le
        calc (1 / 4 : ℝ) ^ 24 * (1 / z.im) ^ 12 * Real.exp (-2 * Real.pi * (1 / z.im))
            = (1 / 4 : ℝ) ^ 24 * ((1 / z.im) ^ 12 * Real.exp (-2 * Real.pi * (1 / z.im))) := by ring
          _ ≤ ((1 / 2 : ℝ) ^ 24 * (1 / 2 : ℝ) ^ 6) *
                ((1 / z.im) ^ 12 * Real.exp (-2 * Real.pi * (1 / z.im))) :=
              mul_le_mul_of_nonneg_right hc hpos
          _ = (1 / 2 : ℝ) ^ 24 * (1 / z.im) ^ 6 *
                ((1 / 2 : ℝ) ^ 6 * (1 / z.im) ^ 6 * Real.exp (-2 * Real.pi * (1 / z.im))) := by ring
      have hstep2 := pow_six_mul_exp_bound hw_im hw_le hs
      calc (1 / 4 : ℝ) ^ 24 * (1 / z.im) ^ 12 * Real.exp (-2 * Real.pi * (1 / z.im))
          ≤ (1 / 2 : ℝ) ^ 24 * (1 / z.im) ^ 6 *
              ((1 / 2 : ℝ) ^ 6 * (1 / z.im) ^ 6 * Real.exp (-2 * Real.pi * (1 / z.im))) := hstep1
        _ ≤ (1 / 2 : ℝ) ^ 24 * (1 / z.im) ^ 6 *
              (w.im ^ 6 * Real.exp (-2 * Real.pi * w.im)) :=
            mul_le_mul_of_nonneg_left hstep2 (by positivity)
        _ = (w.im / z.im) ^ 6 * ((1 / 2 : ℝ) ^ 24 * Real.exp (-2 * Real.pi * w.im)) := by
            rw [div_pow]; ring
        _ ≤ (w.im / z.im) ^ 6 * ‖ModularForm.discriminant w‖ :=
            mul_le_mul_of_nonneg_left hΔw (by positivity)
    have hnonneg : 0 ≤ (1 / 4 : ℝ) * z.im ^ (-(1 : ℝ) / 2) * Real.exp (-Real.pi / (12 * z.im)) := by
      positivity
    exact le_of_pow_le_pow_left₀ (by norm_num : 24 ≠ 0) (norm_nonneg _) hmain24
  · let F : ℝ → ℍ := fun y =>
      UpperHalfPlane.ofComplex (Complex.I * (y⁻¹ : ℝ))
    have hF_tendsto : Tendsto F (nhdsWithin 0 (Set.Ioi 0)) atImInfty := by
      rw [UpperHalfPlane.atImInfty_basis.tendsto_right_iff]
      intro A _
      have hinv : Tendsto (fun y : ℝ => y⁻¹) (nhdsWithin 0 (Set.Ioi 0)) atTop :=
        tendsto_inv_nhdsGT_zero
      filter_upwards [self_mem_nhdsWithin, hinv.eventually (eventually_ge_atTop (max A 1))] with y hy hA
      have hy_pos : 0 < y := hy
      have hinv_pos : 0 < y⁻¹ := inv_pos.mpr hy_pos
      have hcoe : (F y : ℂ) = Complex.I * (y⁻¹ : ℝ) :=
        congrArg UpperHalfPlane.coe (UpperHalfPlane.ofComplex_apply_of_im_pos (by simp [hinv_pos]))
      have him : (F y).im = y⁻¹ := by
        have := congrArg Complex.im hcoe
        simpa using this
      simp only [Set.mem_preimage, Set.mem_Ici, him]
      exact le_trans (le_max_left A 1) hA
    have hprod_tendsto :
        Tendsto (fun y : ℝ => ‖∏' n : ℕ, (1 - eta_q n (F y)) ^ 24‖ ^ ((1 : ℝ) / 24))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
      have h1 := (ModularForm.tendsto_atImInfty_tprod_one_sub_eta_q_pow.comp hF_tendsto).norm
      simp only [norm_one] at h1
      have h2 : ContinuousAt (fun x : ℝ => x ^ ((1 : ℝ) / 24)) 1 :=
        Real.continuousAt_rpow_const 1 _ (Or.inl one_ne_zero)
      have h3 := h2.tendsto.comp h1
      simpa [Function.comp_def] using h3
    refine hprod_tendsto.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    have hy_pos : 0 < y := hy
    let z : ℍ := ⟨Complex.I * y, by simp [hy_pos]⟩
    have hcoe : (F y : ℂ) = Complex.I * (y⁻¹ : ℝ) :=
      congrArg UpperHalfPlane.coe
        (UpperHalfPlane.ofComplex_apply_of_im_pos (by simp [inv_pos.mpr hy_pos]))
    have hSz : ModularGroup.S • z = F y := by
      apply UpperHalfPlane.ext
      rw [UpperHalfPlane.modular_S_smul, hcoe]
      change (-(Complex.I * (y : ℂ)))⁻¹ = Complex.I * (y⁻¹ : ℝ)
      have hyc : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy_pos.ne'
      field_simp [Complex.I_ne_zero, hyc]
      simp [Complex.I_sq, mul_inv_cancel₀ hyc]
    have hpow24 :
        (‖ModularForm.eta (Complex.I * y)‖ /
          (y ^ (-(1 : ℝ) / 2) * Real.exp (-Real.pi / (12 * y)))) ^ 24 =
            ‖∏' n : ℕ, (1 - eta_q n (F y)) ^ 24‖ := by
      have h1 := norm_discriminant_smul ModularGroup.S z
      rw [hSz] at h1
      have hz_im : z.im = y := by simp [z]
      have hFy_im : (F y).im = y⁻¹ := by
        have := congrArg Complex.im hcoe
        simpa using this
      rw [norm_discriminant_eq_norm_eta_pow z, discriminant_eq_q_prod (F y),
        norm_mul, Function.Periodic.norm_qParam, UpperHalfPlane.coe_im, hz_im, hFy_im] at h1
      simp only [div_one, z] at h1
      rw [div_pow, mul_pow, ← Real.rpow_natCast (y ^ (-(1 : ℝ) / 2)) 24,
        ← Real.rpow_mul hy_pos.le, ← Real.exp_nat_mul]
      have hexp1 : (-(1 : ℝ) / 2) * (24 : ℕ) = (-12 : ℝ) := by norm_num
      rw [hexp1, show (-12 : ℝ) = ((-12 : ℤ) : ℝ) by norm_num, Real.rpow_intCast,
        zpow_neg, show (12 : ℤ) = ((12 : ℕ) : ℤ) by rfl, zpow_natCast, h1]
      have hexp2 : (24 : ℕ) * (-Real.pi / (12 * y)) = -2 * Real.pi * y⁻¹ := by
        field_simp; ring
      rw [hexp2]
      have hy12 : (y ^ 12 : ℝ) ≠ 0 := pow_ne_zero 12 hy_pos.ne'
      have hexp_ne : Real.exp (-2 * Real.pi * y⁻¹) ≠ 0 := (Real.exp_pos _).ne'
      have hratio : (y⁻¹ / y) ^ 6 = (y ^ 12)⁻¹ := by
        rw [div_eq_mul_inv, ← mul_inv, ← pow_two, inv_pow, ← pow_mul]
      rw [hratio]
      field_simp [hy12, hexp_ne]
    rw [← hpow24, ← Real.rpow_natCast _ 24, ← Real.rpow_mul (by positivity)]
    norm_num
