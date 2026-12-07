import OMAStatements.S_mo_120742
import Mathlib

/-!
# An inner function with |θ(w)|² ≤ 1 − √(1 − |w|²) (`mo-120742`)

Witness: `θ(z) = z · exp(−6 F(z))`, `F(z) = Σ_k 2^(−k) K(z^(4^k))`, `K(u) = (1+u)/(1−u)`.
`Re K > 0` on the disc gives `|θ| ≤ 1`; the term with `4^k ≈ 1/(1−|z|)` gives `Re F ≥ √(1−|z|)/6`,
hence the growth bound. Radial limits: `Σ 2^(−k/2) |1 − e^(i 4^k t)|^(−1/2)` has finite integral over a
period (`n • x` preserves Haar measure on `AddCircle (2π)`), so it is finite a.e.; then
`Σ 2^(−k)/|1 − e^(i 4^k t)| < ∞` and dominated convergence (Tannery) gives a limit of `F` with real
part `0`, so `|θ| → 1`.
-/

open Complex Filter Topology MeasureTheory

namespace OMA.P_mo_120742

noncomputable def K (u : ℂ) : ℂ := (1 + u) / (1 - u)

noncomputable def term (k : ℕ) (z : ℂ) : ℂ := ((1 / 2 : ℂ) ^ k) * K (z ^ (4 ^ k))

noncomputable def F (z : ℂ) : ℂ := ∑' k, term k z

noncomputable def θ (z : ℂ) : ℂ := z * Complex.exp (-6 * F z)

/-! ## Algebra of K -/

lemma re_K (u : ℂ) (hu : u ≠ 1) : (K u).re = (1 - ‖u‖ ^ 2) / ‖1 - u‖ ^ 2 := by
  rw [K, Complex.div_re, Complex.sq_norm, Complex.sq_norm, ← add_div]
  congr 1
  simp [Complex.normSq_apply]
  ring

lemma norm_K_le (u : ℂ) (hu1 : ‖u‖ ≤ 1) (hu : u ≠ 1) : ‖K u‖ ≤ 2 / ‖1 - u‖ := by
  rw [K, norm_div]
  apply div_le_div_of_nonneg_right _ (norm_nonneg _)
  calc ‖1 + u‖ ≤ ‖(1 : ℂ)‖ + ‖u‖ := norm_add_le _ _
    _ ≤ 2 := by simp; linarith

/-! ## Convergence inside the disc -/

lemma norm_term_le {R : ℝ} (hR : R < 1) (k : ℕ) (z : ℂ) (hz : ‖z‖ ≤ R) :
    ‖term k z‖ ≤ (1 / 2 : ℝ) ^ k * (2 / (1 - R)) := by
  have hzN : ‖z ^ (4 ^ k)‖ ≤ R := by
    rw [norm_pow]
    calc ‖z‖ ^ (4 ^ k) ≤ ‖z‖ :=
          pow_le_of_le_one (norm_nonneg _) (by linarith) (pow_ne_zero _ (by norm_num))
      _ ≤ R := hz
  have h1 : 1 - R ≤ ‖1 - z ^ (4 ^ k)‖ := by
    have := norm_sub_norm_le (1 : ℂ) (z ^ (4 ^ k))
    simp only [norm_one] at this
    linarith
  have hne : z ^ (4 ^ k) ≠ 1 := by
    intro h
    rw [h, norm_one] at hzN
    linarith
  have hK := norm_K_le _ (by linarith) hne
  have h2 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
  rw [term, norm_mul, norm_pow, h2]
  gcongr
  exact hK.trans (div_le_div_of_nonneg_left (by norm_num) (by linarith) h1)

lemma summable_bound (R : ℝ) : Summable (fun k : ℕ => (1 / 2 : ℝ) ^ k * (2 / (1 - R))) :=
  (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_right _

lemma summable_term {z : ℂ} (hz : ‖z‖ < 1) : Summable (fun k => term k z) :=
  Summable.of_norm_bounded (summable_bound ‖z‖) (fun k => norm_term_le hz k z le_rfl)

lemma differentiableOn_term {R : ℝ} (hR : R < 1) (k : ℕ) :
    DifferentiableOn ℂ (term k) (Metric.ball 0 R) := by
  intro z hz
  have hz' : ‖z‖ < R := by rwa [Metric.mem_ball, dist_zero_right] at hz
  have hne : 1 - z ^ (4 ^ k) ≠ 0 := by
    intro h
    have h1 : z ^ (4 ^ k) = 1 := (sub_eq_zero.mp h).symm
    have h2 : ‖z ^ (4 ^ k)‖ < 1 := by
      rw [norm_pow]
      exact pow_lt_one₀ (norm_nonneg _) (by linarith) (pow_ne_zero _ (by norm_num))
    rw [h1, norm_one] at h2
    exact lt_irrefl _ h2
  apply DifferentiableAt.differentiableWithinAt
  unfold term K
  exact (differentiableAt_const _).mul (((differentiableAt_const _).add
    (differentiableAt_pow _)).div ((differentiableAt_const _).sub (differentiableAt_pow _)) hne)

lemma differentiableOn_F : DifferentiableOn ℂ F (Metric.ball 0 1) := by
  intro z hz
  have hz' : ‖z‖ < 1 := by rwa [Metric.mem_ball, dist_zero_right] at hz
  have hR : (‖z‖ + 1) / 2 < 1 := by linarith
  have hD : DifferentiableOn ℂ F (Metric.ball 0 ((‖z‖ + 1) / 2)) :=
    differentiableOn_tsum_of_summable_norm (summable_bound _)
      (fun k => differentiableOn_term hR k) Metric.isOpen_ball
      (fun k w hw => norm_term_le hR k w (by
        rw [Metric.mem_ball, dist_zero_right] at hw; exact hw.le))
  have hzR : z ∈ Metric.ball (0 : ℂ) ((‖z‖ + 1) / 2) := by
    rw [Metric.mem_ball, dist_zero_right]; linarith
  exact (hD.differentiableAt (Metric.isOpen_ball.mem_nhds hzR)).differentiableWithinAt

/-! ## The growth bound -/

lemma re_term (k : ℕ) (z : ℂ) : (term k z).re = (1 / 2 : ℝ) ^ k * (K (z ^ (4 ^ k))).re := by
  have : ((1 / 2 : ℂ) ^ k) = (((1 / 2 : ℝ) ^ k : ℝ) : ℂ) := by push_cast; ring
  rw [term, this, Complex.re_ofReal_mul]

lemma re_term_nonneg {z : ℂ} (hz : ‖z‖ < 1) (k : ℕ) : 0 ≤ (term k z).re := by
  have h2 : ‖z ^ (4 ^ k)‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hz (pow_ne_zero _ (by norm_num))
  have hne : z ^ (4 ^ k) ≠ 1 := by
    intro h; rw [h, norm_one] at h2; exact lt_irrefl _ h2
  rw [re_term, re_K _ hne]
  have : ‖z ^ (4 ^ k)‖ ^ 2 < 1 := by nlinarith [norm_nonneg (z ^ (4 ^ k))]
  have : 0 ≤ 1 - ‖z ^ (4 ^ k)‖ ^ 2 := by linarith
  positivity

lemma exists_k {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) :
    ∃ k : ℕ, 1 ≤ (4 : ℝ) ^ k * (1 - r) ∧ (4 : ℝ) ^ k * (1 - r) ≤ 4 := by
  have hr : (0 : ℝ) < 1 - r := by linarith
  obtain ⟨n, hn1, hn2⟩ := exists_nat_pow_near (x := 1 / (1 - r))
    (by rw [le_div_iff₀ hr]; linarith) (by norm_num : (1 : ℝ) < 4)
  refine ⟨n + 1, ?_, ?_⟩
  · have := (div_lt_iff₀ hr).mp hn2
    linarith
  · rw [pow_succ]
    have := (le_div_iff₀ hr).mp hn1
    nlinarith

lemma re_term_big {z : ℂ} (hz : ‖z‖ < 1) (k : ℕ) (hk1 : 1 ≤ (4 : ℝ) ^ k * (1 - ‖z‖))
    (hk2 : (4 : ℝ) ^ k * (1 - ‖z‖) ≤ 4) : Real.sqrt (1 - ‖z‖) / 6 ≤ (term k z).re := by
  set u := z ^ (4 ^ k) with hu
  have ha : ‖u‖ ≤ Real.exp (-1) := by
    rw [hu, norm_pow]
    have h1 : ‖z‖ ≤ Real.exp (‖z‖ - 1) := by linarith [Real.add_one_le_exp (‖z‖ - 1)]
    calc ‖z‖ ^ (4 ^ k) ≤ (Real.exp (‖z‖ - 1)) ^ (4 ^ k) :=
          pow_le_pow_left₀ (norm_nonneg _) h1 _
      _ = Real.exp (((4 ^ k : ℕ) : ℝ) * (‖z‖ - 1)) := (Real.exp_nat_mul _ _).symm
      _ ≤ Real.exp (-1) := by
          apply Real.exp_le_exp.mpr
          push_cast
          have : (4 : ℝ) ^ k * (‖z‖ - 1) = -((4 : ℝ) ^ k * (1 - ‖z‖)) := by ring
          linarith
  have he := Real.exp_neg_one_lt_d9
  have ha1 : ‖u‖ < 1 := by linarith
  have hne : u ≠ 1 := by intro h; rw [h, norm_one] at ha1; exact lt_irrefl _ ha1
  have hReK : 0.45 ≤ (K u).re := by
    rw [re_K _ hne]
    have hd : ‖1 - u‖ ≤ 1 + ‖u‖ := by
      have := norm_sub_le (1 : ℂ) u
      rwa [norm_one] at this
    have hpos : 0 < ‖1 - u‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hne))
    rw [le_div_iff₀ (by positivity)]
    have hsq : ‖1 - u‖ ^ 2 ≤ (1 + ‖u‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hd 2
    have h0 := norm_nonneg u
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 1 + ‖u‖)
      (by linarith : (0 : ℝ) ≤ 0.55 - 1.45 * ‖u‖)]
  have h4 : (4 : ℝ) ^ k * ((1 / 2 : ℝ) ^ k) ^ 2 = 1 := by
    rw [sq, ← mul_pow, ← mul_pow]; norm_num
  have hw : Real.sqrt (1 - ‖z‖) ≤ 2 * (1 / 2 : ℝ) ^ k := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    have hw2 : (0 : ℝ) ≤ ((1 / 2 : ℝ) ^ k) ^ 2 := by positivity
    nlinarith [mul_le_mul_of_nonneg_right hk2 hw2]
  rw [re_term]
  have hw0 : 0 ≤ (1 / 2 : ℝ) ^ k := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hReK hw0]

lemma re_F_ge {z : ℂ} (hz : ‖z‖ < 1) : Real.sqrt (1 - ‖z‖) / 6 ≤ (F z).re := by
  obtain ⟨k, hk1, hk2⟩ := exists_k (norm_nonneg z) hz
  rw [F, Complex.re_tsum (summable_term hz)]
  have hs : Summable (fun k => (term k z).re) := Complex.reCLM.summable (summable_term hz)
  exact (re_term_big hz k hk1 hk2).trans (hs.le_tsum k (fun j _ => re_term_nonneg hz j))

lemma norm_θ (z : ℂ) : ‖θ z‖ = ‖z‖ * Real.exp (-6 * (F z).re) := by
  rw [θ, norm_mul, Complex.norm_exp]
  congr 2
  simp

lemma final_ineq {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) :
    r ^ 2 * Real.exp (-2 * Real.sqrt (1 - r)) ≤ 1 - Real.sqrt (1 - r ^ 2) := by
  set s := Real.sqrt (1 - r)
  set q := Real.sqrt (1 - r ^ 2)
  have hs2 : s ^ 2 = 1 - r := Real.sq_sqrt (by linarith)
  have hq2 : q ^ 2 = 1 - r ^ 2 := Real.sq_sqrt (by nlinarith)
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hq0 : 0 ≤ q := Real.sqrt_nonneg _
  have hq1 : q ≤ 1 := by nlinarith
  have hqs : q ≤ 2 * s := by nlinarith
  have hexp : 1 + q ≤ Real.exp (2 * s) := by linarith [Real.add_one_le_exp (2 * s)]
  have hE : (1 + q) * Real.exp (-2 * s) ≤ 1 := by
    rw [show -2 * s = -(2 * s) by ring, Real.exp_neg]
    exact (mul_inv_le_iff₀ (Real.exp_pos _)).mpr (by linarith)
  have key : r ^ 2 = (1 - q) * (1 + q) := by
    rw [show (1 - q) * (1 + q) = 1 - q ^ 2 by ring, hq2]; ring
  rw [key]
  have : 0 ≤ 1 - q := by linarith
  calc (1 - q) * (1 + q) * Real.exp (-2 * s) = (1 - q) * ((1 + q) * Real.exp (-2 * s)) := by ring
    _ ≤ (1 - q) * 1 := mul_le_mul_of_nonneg_left hE this
    _ = 1 - q := by ring

lemma bound {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) 1) :
    ‖θ w‖ ^ 2 ≤ 1 - Real.sqrt (1 - ‖w‖ ^ 2) := by
  have hw' : ‖w‖ < 1 := by rwa [Metric.mem_ball, dist_zero_right] at hw
  rw [norm_θ, mul_pow]
  have hF := re_F_ge hw'
  have h1 : Real.exp (-6 * (F w).re) ^ 2 ≤ Real.exp (-2 * Real.sqrt (1 - ‖w‖)) := by
    rw [sq, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  calc ‖w‖ ^ 2 * Real.exp (-6 * (F w).re) ^ 2
      ≤ ‖w‖ ^ 2 * Real.exp (-2 * Real.sqrt (1 - ‖w‖)) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ ≤ _ := final_ineq (norm_nonneg _) hw'

lemma bounded {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) 1) : ‖θ w‖ ≤ 1 := by
  have hw' : ‖w‖ < 1 := by rwa [Metric.mem_ball, dist_zero_right] at hw
  rw [norm_θ]
  have h0 : 0 ≤ (F w).re := le_trans (by positivity) (re_F_ge hw')
  calc ‖w‖ * Real.exp (-6 * (F w).re) ≤ 1 * 1 := by
        apply mul_le_mul hw'.le _ (by positivity) zero_le_one
        rw [Real.exp_le_one_iff]; linarith
    _ = 1 := by norm_num

lemma θ_zero : θ 0 = 0 := by simp [θ]

/-! ## Radial limits -/

noncomputable def e (k : ℕ) (t : ℝ) : ℂ := Complex.exp (((4 : ℝ) ^ k * t : ℝ) * I)

def Good (t : ℝ) : Prop :=
  (∀ k : ℕ, e k t ≠ 1) ∧ Summable (fun k : ℕ => (1 / 2 : ℝ) ^ k / ‖1 - e k t‖)

instance fact_two_pi : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

/-- `|1 - x|^{-1/2}` on the circle, in `ℝ≥0∞` (so it is `⊤` at the point `1`). -/
noncomputable def hC (x : AddCircle (2 * Real.pi)) : ENNReal :=
  (ENNReal.ofReal ‖1 - (AddCircle.toCircle x : ℂ)‖) ^ (-(1 / 2 : ℝ))

noncomputable def G (x : AddCircle (2 * Real.pi)) : ENNReal :=
  ∑' k : ℕ, ENNReal.ofReal (Real.sqrt ((1 / 2 : ℝ) ^ k)) * hC (((4 : ℤ) ^ k) • x)

lemma e_eq (k : ℕ) (t : ℝ) :
    e k t = (AddCircle.toCircle (((4 : ℤ) ^ k) • (t : AddCircle (2 * Real.pi))) : ℂ) := by
  rw [← QuotientAddGroup.mk_zsmul, AddCircle.toCircle_apply_mk, Circle.coe_exp, e]
  congr 1
  rw [zsmul_eq_mul]
  push_cast
  field_simp

lemma measurable_hC : Measurable hC := by
  unfold hC
  have : Continuous (fun x : AddCircle (2 * Real.pi) => ‖1 - (AddCircle.toCircle x : ℂ)‖) :=
    (continuous_const.sub (continuous_subtype_val.comp AddCircle.continuous_toCircle)).norm
  exact this.measurable.ennreal_ofReal.pow_const _

lemma measurable_zsmul (n : ℤ) : Measurable (fun x : AddCircle (2 * Real.pi) => n • x) :=
  (continuous_zsmul n).measurable

lemma norm_one_sub_exp_ge (s : ℝ) (hs : |s| ≤ Real.pi) :
    2 / Real.pi * |s| ≤ ‖1 - Complex.exp (s * I)‖ := by
  have hsq : ‖1 - Complex.exp (s * I)‖ ^ 2 = 2 - 2 * Real.cos s := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.one_re, Complex.exp_ofReal_mul_I_re, Complex.sub_im,
      Complex.one_im, Complex.exp_ofReal_mul_I_im]
    nlinarith [Real.sin_sq_add_cos_sq s]
  have hc := Real.cos_le_one_sub_mul_cos_sq hs
  have h0 : 0 ≤ 2 / Real.pi * |s| := by positivity
  rw [← pow_le_pow_iff_left₀ h0 (norm_nonneg _) two_ne_zero, hsq, mul_pow, sq_abs]
  have hπ : 0 < Real.pi := Real.pi_pos
  have : (2 / Real.pi) ^ 2 * s ^ 2 = 2 * (2 / Real.pi ^ 2 * s ^ 2) := by field_simp
  linarith

lemma hC_coe (s : ℝ) : hC (s : AddCircle (2 * Real.pi)) =
    (ENNReal.ofReal ‖1 - Complex.exp (s * I)‖) ^ (-(1 / 2 : ℝ)) := by
  have : 2 * Real.pi / (2 * Real.pi) * s = s := by field_simp
  rw [hC, AddCircle.toCircle_apply_mk, this, Circle.coe_exp]

lemma ennrpow_anti {x y : ENNReal} (h : x ≤ y) : y ^ (-(1 / 2 : ℝ)) ≤ x ^ (-(1 / 2 : ℝ)) := by
  rw [ENNReal.rpow_neg, ENNReal.rpow_neg, ENNReal.inv_le_inv]
  exact ENNReal.rpow_le_rpow h (by norm_num)

lemma hC_le (s : ℝ) (hs : s ∈ Set.Ioc 0 (2 * Real.pi)) :
    hC (s : AddCircle (2 * Real.pi)) ≤
      (ENNReal.ofReal (2 / Real.pi * s)) ^ (-(1 / 2 : ℝ)) +
      (ENNReal.ofReal (2 / Real.pi * (2 * Real.pi - s))) ^ (-(1 / 2 : ℝ)) := by
  rw [hC_coe]
  by_cases h : s ≤ Real.pi
  · refine le_trans ?_ le_self_add
    apply ennrpow_anti
    apply ENNReal.ofReal_le_ofReal
    have := norm_one_sub_exp_ge s (by rw [abs_of_pos hs.1]; exact h)
    rwa [abs_of_pos hs.1] at this
  · refine le_trans ?_ le_add_self
    apply ennrpow_anti
    apply ENNReal.ofReal_le_ofReal
    have hneg : s - 2 * Real.pi ≤ 0 := by linarith [hs.2]
    have h' : |s - 2 * Real.pi| ≤ Real.pi := by rw [abs_of_nonpos hneg]; linarith
    have := norm_one_sub_exp_ge (s - 2 * Real.pi) h'
    rw [abs_of_nonpos hneg] at this
    have he : Complex.exp (((s - 2 * Real.pi : ℝ) : ℂ) * I) = Complex.exp (s * I) := by
      push_cast
      rw [sub_mul, Complex.exp_sub, Complex.exp_two_pi_mul_I, div_one]
    rw [he] at this
    linarith

lemma fin_aux (f : ℝ → ℝ) (hf : IntervalIntegrable f volume 0 (2 * Real.pi)) (g : ℝ → ENNReal)
    (hg : ∀ s ∈ Set.Ioo 0 (2 * Real.pi), g s = ENNReal.ofReal (f s)) :
    ∫⁻ s in Set.Ioo 0 (2 * Real.pi), g s ≠ ⊤ := by
  rw [setLIntegral_congr_fun measurableSet_Ioo hg]
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (by positivity)] at hf
  refine ne_top_of_le_ne_top hf.2.ne (lintegral_mono fun s => ?_)
  rw [Real.enorm_eq_ofReal_abs]
  exact ENNReal.ofReal_le_ofReal (le_abs_self _)

/-- the real-analysis core: `∫ |1 - e^{is}|^{-1/2} ds < ∞` -/
lemma lintegral_hC : ∫⁻ x, hC x ≠ ⊤ := by
  have hπ : 0 < Real.pi := Real.pi_pos
  rw [← AddCircle.lintegral_preimage (2 * Real.pi) 0 hC, zero_add,
    ← setLIntegral_congr Ioo_ae_eq_Ioc]
  refine ne_top_of_le_ne_top ?_
    (setLIntegral_mono' measurableSet_Ioo (fun s hs => hC_le s ⟨hs.1, hs.2.le⟩))
  rw [lintegral_add_left (f := fun s : ℝ => (ENNReal.ofReal (2 / Real.pi * s)) ^ (-(1 / 2 : ℝ)))
    ((measurable_const.mul measurable_id).ennreal_ofReal.pow_const _)]
  have hr : (-1 : ℝ) < -(1 / 2) := by norm_num
  refine ENNReal.add_ne_top.mpr ⟨?_, ?_⟩
  · refine fin_aux (fun s => (2 / Real.pi) ^ (-(1 / 2 : ℝ)) * s ^ (-(1 / 2 : ℝ)))
      ((intervalIntegral.intervalIntegrable_rpow' hr).const_mul _) _ (fun s hs => ?_)
    rw [ENNReal.ofReal_rpow_of_pos (by have := hs.1; positivity),
      Real.mul_rpow (by positivity) hs.1.le]
  · have h1 := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 2 * Real.pi) hr).comp_sub_left
      (2 * Real.pi)
    simp only [sub_zero, sub_self] at h1
    refine fin_aux (fun s => (2 / Real.pi) ^ (-(1 / 2 : ℝ)) * (2 * Real.pi - s) ^ (-(1 / 2 : ℝ)))
      (h1.symm.const_mul _) _ (fun s hs => ?_)
    have : 0 < 2 * Real.pi - s := by linarith [hs.2]
    rw [ENNReal.ofReal_rpow_of_pos (by positivity), Real.mul_rpow (by positivity) this.le]

lemma lintegral_hC_zsmul (n : ℤ) (hn : n ≠ 0) : ∫⁻ x, hC (n • x) = ∫⁻ x, hC x :=
  (Measure.measurePreserving_zsmul (volume : Measure (AddCircle (2 * Real.pi))) hn).lintegral_comp
    measurable_hC

lemma summable_sqrt_half : Summable (fun k : ℕ => Real.sqrt ((1 / 2 : ℝ) ^ k)) := by
  have h : ∀ k : ℕ, Real.sqrt ((1 / 2 : ℝ) ^ k) = Real.sqrt (1 / 2) ^ k := fun k =>
    by rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_natCast,
      ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num), mul_comm]
  simp_rw [h]
  exact summable_geometric_of_lt_one (Real.sqrt_nonneg _)
    (by rw [Real.sqrt_lt' one_pos]; norm_num)

lemma measurable_G_term (k : ℕ) : Measurable (fun x : AddCircle (2 * Real.pi) =>
    ENNReal.ofReal (Real.sqrt ((1 / 2 : ℝ) ^ k)) * hC (((4 : ℤ) ^ k) • x)) :=
  (measurable_hC.comp (measurable_zsmul _)).const_mul _

lemma lintegral_G : ∫⁻ x, G x ≠ ⊤ := by
  unfold G
  rw [lintegral_tsum (fun k => (measurable_G_term k).aemeasurable)]
  have : ∀ k : ℕ, ∫⁻ x, ENNReal.ofReal (Real.sqrt ((1 / 2 : ℝ) ^ k)) * hC (((4 : ℤ) ^ k) • x)
      = ENNReal.ofReal (Real.sqrt ((1 / 2 : ℝ) ^ k)) * ∫⁻ x, hC x := by
    intro k
    rw [lintegral_const_mul (f := fun x => hC (((4 : ℤ) ^ k) • x)) _
      (measurable_hC.comp (measurable_zsmul _)),
      lintegral_hC_zsmul _ (pow_ne_zero _ (by norm_num))]
  simp_rw [this]
  rw [ENNReal.tsum_mul_right, ← ENNReal.ofReal_tsum_of_nonneg (fun k => Real.sqrt_nonneg _)
    summable_sqrt_half]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top lintegral_hC

lemma ae_G : ∀ᵐ x : AddCircle (2 * Real.pi), G x < ⊤ :=
  ae_lt_top (Measurable.ennreal_tsum measurable_G_term) lintegral_G

lemma summable_sq_of_summable {a : ℕ → ℝ} (ha : ∀ k, 0 ≤ a k) (h : Summable a) :
    Summable (fun k => a k ^ 2) := by
  have ht := h.tendsto_atTop_zero
  have h1 : ∀ᶠ k in atTop, a k ≤ 1 := ht.eventually (ge_mem_nhds one_pos)
  refine Summable.of_norm_bounded_eventually_nat h ?_
  filter_upwards [h1] with k hk
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  nlinarith [ha k]

lemma good_of_G {t : ℝ} (h : G (t : AddCircle (2 * Real.pi)) < ⊤) : Good t := by
  have hne : ∀ k : ℕ, ‖1 - e k t‖ ≠ 0 := by
    intro k h0
    have := ENNReal.ne_top_of_tsum_ne_top h.ne k
    rw [e_eq] at h0
    rw [hC, h0, ENNReal.ofReal_zero, ENNReal.zero_rpow_of_neg (by norm_num)] at this
    exact this (ENNReal.mul_top (ENNReal.ofReal_pos.mpr (Real.sqrt_pos.mpr (by positivity))).ne')
  refine ⟨fun k hk => hne k (by simp [hk]), ?_⟩
  have hs := ENNReal.summable_toReal h.ne
  have hpos : ∀ k, 0 < ‖1 - e k t‖ := fun k => lt_of_le_of_ne (norm_nonneg _) (hne k).symm
  have hs2 := summable_sq_of_summable (fun k => ENNReal.toReal_nonneg) hs
  refine hs2.congr fun k => ?_
  rw [e_eq, hC, ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.sqrt_nonneg _),
    ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal (norm_nonneg _), mul_pow,
    Real.sq_sqrt (by positivity), div_eq_mul_inv]
  congr 1
  rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _), ← Real.rpow_neg_one]
  norm_num
  exact Real.rpow_neg_one _

/-- transfer from the circle to `ℝ`, one period at a time -/
lemma ae_good : ∀ᵐ t : ℝ, Good t := by
  have hp : (0 : ℝ) < 2 * Real.pi := by positivity
  have hI : ∀ n : ℤ, ∀ᵐ t ∂(volume.restrict
      (Set.Ioc (0 + n • (2 * Real.pi)) (0 + n • (2 * Real.pi) + 2 * Real.pi))), Good t := by
    intro n
    have h := (AddCircle.measurePreserving_mk (2 * Real.pi)
      (0 + n • (2 * Real.pi))).quasiMeasurePreserving.ae ae_G
    exact h.mono fun t ht => good_of_G ht
  have hU : (⋃ n : ℤ, Set.Ioc (0 + n • (2 * Real.pi)) (0 + n • (2 * Real.pi) + 2 * Real.pi))
      = Set.univ := by
    rw [← iUnion_Ioc_add_zsmul hp (0 : ℝ)]
    congr! 3 with n
    rw [add_zsmul, one_zsmul, add_assoc]
  rw [← Measure.restrict_univ (μ := (volume : Measure ℝ)), ← hU, ae_restrict_iUnion_iff]
  exact hI

lemma re_K_circle (s : ℝ) (h : Complex.exp (s * I) ≠ 1) : (K (Complex.exp (s * I))).re = 0 := by
  rw [re_K _ h, Complex.norm_exp_ofReal_mul_I]
  simp

lemma norm_e (k : ℕ) (t : ℝ) : ‖e k t‖ = 1 := Complex.norm_exp_ofReal_mul_I _

lemma pow_mul_exp (k : ℕ) (r t : ℝ) :
    ((r : ℂ) * Complex.exp (t * I)) ^ (4 ^ k) = ((r ^ (4 ^ k) : ℝ) : ℂ) * e k t := by
  rw [mul_pow, ← Complex.exp_nat_mul, e]
  push_cast
  congr 2
  ring

lemma key_ineq (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (w : ℂ) (hw : ‖w‖ = 1) :
    ‖1 - w‖ ≤ 2 * ‖1 - (ρ : ℂ) * w‖ := by
  have h1 : ‖1 - w‖ ≤ ‖1 - (ρ : ℂ) * w‖ + ‖(ρ : ℂ) * w - w‖ := by
    calc ‖1 - w‖ = ‖(1 - (ρ : ℂ) * w) + ((ρ : ℂ) * w - w)‖ := by ring_nf
      _ ≤ _ := norm_add_le _ _
  have h2 : ‖(ρ : ℂ) * w - w‖ = 1 - ρ := by
    rw [show (ρ : ℂ) * w - w = ((ρ - 1 : ℝ) : ℂ) * w by push_cast; ring, norm_mul, hw,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith)]
    ring
  have h3 : 1 - ρ ≤ ‖1 - (ρ : ℂ) * w‖ := by
    have := norm_sub_norm_le (1 : ℂ) ((ρ : ℂ) * w)
    rw [norm_one, norm_mul, hw, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hρ0] at this
    linarith
  linarith

lemma radial_F {t : ℝ} (ht : Good t) :
    Tendsto (fun r : ℝ => F (r * Complex.exp (t * I))) (𝓝[<] 1)
      (𝓝 (∑' k, ((1 / 2 : ℂ) ^ k) * K (e k t))) := by
  have hfun : (fun r : ℝ => F (r * Complex.exp (t * I))) =
      fun r : ℝ => ∑' k, (1 / 2 : ℂ) ^ k * K (((r ^ (4 ^ k) : ℝ) : ℂ) * e k t) := by
    funext r
    simp only [F, term, pow_mul_exp]
  rw [hfun]
  refine tendsto_tsum_of_dominated_convergence
    (bound := fun k => 4 * ((1 / 2 : ℝ) ^ k / ‖1 - e k t‖)) (ht.2.mul_left 4) ?_ ?_
  · intro k
    have hne : (1 : ℂ) - (((1 : ℝ) ^ (4 ^ k) : ℝ) : ℂ) * e k t ≠ 0 := by
      simp only [one_pow, Complex.ofReal_one, one_mul]
      exact sub_ne_zero.mpr (Ne.symm (ht.1 k))
    have hc : ContinuousAt
        (fun r : ℝ => (1 / 2 : ℂ) ^ k * K (((r ^ (4 ^ k) : ℝ) : ℂ) * e k t)) 1 := by
      unfold K
      have h1 : Continuous (fun r : ℝ => (((r ^ (4 ^ k) : ℝ) : ℂ) * e k t)) :=
        (Complex.continuous_ofReal.comp (continuous_pow _)).mul continuous_const
      exact continuousAt_const.mul ((continuousAt_const.add h1.continuousAt).div
        (continuousAt_const.sub h1.continuousAt) hne)
    have := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Iio 1))
    simpa using this
  · filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with r hr k
    have hρ0 : 0 ≤ r ^ (4 ^ k) := pow_nonneg hr.1.le _
    have hρ1 : r ^ (4 ^ k) < 1 := pow_lt_one₀ hr.1.le hr.2 (pow_ne_zero _ (by norm_num))
    have hnorm : ‖(((r ^ (4 ^ k) : ℝ) : ℂ) * e k t)‖ = r ^ (4 ^ k) := by
      rw [norm_mul, norm_e, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hρ0, mul_one]
    have hne : (((r ^ (4 ^ k) : ℝ) : ℂ) * e k t) ≠ 1 := by
      intro h; rw [h, norm_one] at hnorm; linarith
    have hK := norm_K_le _ (by rw [hnorm]; exact hρ1.le) hne
    have hkey := key_ineq (r ^ (4 ^ k)) hρ0 hρ1.le (e k t) (norm_e k t)
    have hpos : 0 < ‖1 - e k t‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm (ht.1 k)))
    have hpos2 : 0 < ‖1 - (((r ^ (4 ^ k) : ℝ) : ℂ) * e k t)‖ :=
      norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hne))
    have h2 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
    rw [norm_mul, norm_pow, h2]
    have hw0 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ k := by positivity
    calc (1 / 2 : ℝ) ^ k * ‖K (((r ^ (4 ^ k) : ℝ) : ℂ) * e k t)‖
        ≤ (1 / 2 : ℝ) ^ k * (2 / ‖1 - (((r ^ (4 ^ k) : ℝ) : ℂ) * e k t)‖) :=
          mul_le_mul_of_nonneg_left hK hw0
      _ ≤ (1 / 2 : ℝ) ^ k * (4 / ‖1 - e k t‖) := by
          apply mul_le_mul_of_nonneg_left _ hw0
          rw [div_le_div_iff₀ hpos2 hpos]
          linarith
      _ = 4 * ((1 / 2 : ℝ) ^ k / ‖1 - e k t‖) := by ring

lemma re_half_mul (k : ℕ) (w : ℂ) : ((1 / 2 : ℂ) ^ k * w).re = (1 / 2 : ℝ) ^ k * w.re := by
  have : ((1 / 2 : ℂ) ^ k) = (((1 / 2 : ℝ) ^ k : ℝ) : ℂ) := by push_cast; ring
  rw [this, Complex.re_ofReal_mul]

lemma re_limit_zero {t : ℝ} (ht : Good t) : (∑' k, ((1 / 2 : ℂ) ^ k) * K (e k t)).re = 0 := by
  have hs : Summable (fun k => (1 / 2 : ℂ) ^ k * K (e k t)) := by
    refine Summable.of_norm_bounded (ht.2.mul_left 2) (fun k => ?_)
    have h2 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
    rw [norm_mul, norm_pow, h2]
    have hK := norm_K_le (e k t) (norm_e k t).le (ht.1 k)
    have hw0 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ k := by positivity
    calc (1 / 2 : ℝ) ^ k * ‖K (e k t)‖ ≤ (1 / 2 : ℝ) ^ k * (2 / ‖1 - e k t‖) :=
          mul_le_mul_of_nonneg_left hK hw0
      _ = 2 * ((1 / 2 : ℝ) ^ k / ‖1 - e k t‖) := by ring
  rw [Complex.re_tsum hs]
  have : ∀ k, ((1 / 2 : ℂ) ^ k * K (e k t)).re = 0 := by
    intro k
    have h := re_K_circle ((4 : ℝ) ^ k * t) (ht.1 k)
    rw [re_half_mul, show (K (e k t)).re = 0 from h, mul_zero]
  exact (tsum_congr this).trans tsum_zero

lemma radial_θ {t : ℝ} (ht : Good t) : ∃ l : ℂ, ‖l‖ = 1 ∧
    Tendsto (fun r : ℝ => θ (r * Complex.exp (t * I))) (𝓝[<] 1) (𝓝 l) := by
  refine ⟨Complex.exp (t * I) * Complex.exp (-6 * ∑' k, ((1 / 2 : ℂ) ^ k) * K (e k t)), ?_, ?_⟩
  · have h := re_limit_zero ht
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_exp, Complex.mul_re, h]
    simp
  · have hF := radial_F ht
    have h0 : Tendsto (fun r : ℝ => (r : ℂ)) (𝓝[<] 1) (𝓝 1) := by
      have := (Complex.continuous_ofReal.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Set.Iio 1))
      simpa using this
    have h1 : Tendsto (fun r : ℝ => (r : ℂ) * Complex.exp (t * I)) (𝓝[<] 1)
        (𝓝 (Complex.exp (t * I))) := by
      simpa using h0.mul_const (Complex.exp (t * I))
    exact h1.mul ((hF.const_mul (-6)).cexp)

theorem main : ∃ θ : ℂ → ℂ, DifferentiableOn ℂ θ (Metric.ball 0 1) ∧
    (∃ C : ℝ, ∀ w ∈ Metric.ball (0 : ℂ) 1, ‖θ w‖ ≤ C) ∧
    (∀ᵐ t : ℝ, ∃ l : ℂ, ‖l‖ = 1 ∧
      Filter.Tendsto (fun r : ℝ => θ (r * Complex.exp (t * Complex.I)))
        (nhdsWithin 1 (Set.Iio 1)) (nhds l)) ∧
    θ 0 = 0 ∧
    ∀ w ∈ Metric.ball (0 : ℂ) 1, ‖θ w‖ ^ 2 ≤ 1 - Real.sqrt (1 - ‖w‖ ^ 2) := by
  refine ⟨θ, ?_, ⟨1, fun w hw => bounded hw⟩, ?_, θ_zero, fun w hw => bound hw⟩
  · have hF := differentiableOn_F
    intro z hz
    exact (differentiableWithinAt_id.mul ((hF z hz).const_mul (-6)).cexp)
  · filter_upwards [ae_good] with t ht
    exact radial_θ ht

end OMA.P_mo_120742

theorem OMA.solution : type_of% @OMA.S_mo_120742.main :=
  OMA.P_mo_120742.main
