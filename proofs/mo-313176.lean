import OMAStatements.S_mo_313176
import Mathlib


namespace W200S

open Real Filter Topology

noncomputable def rr (t : ℝ) : ℝ := √(1 + t ^ 2)

noncomputable def ff (t : ℝ) : ℝ := arsinh t ^ 2 / 2 - 2 * (rr t - t)

noncomputable def gg (t : ℝ) : ℝ := (arsinh t + 2 * (rr t - t)) / rr t

lemma rr_pos (t : ℝ) : 0 < rr t := Real.sqrt_pos.2 (by positivity)

lemma rr_sq (t : ℝ) : rr t ^ 2 = 1 + t ^ 2 := Real.sq_sqrt (by positivity)

lemma rr_gt (t : ℝ) : t < rr t := by
  have h1 := rr_sq t
  have h2 := rr_pos t
  nlinarith

lemma rr_gt' (t : ℝ) : -t < rr t := by
  have h1 := rr_sq t
  have h2 := rr_pos t
  nlinarith

lemma rr_le (t : ℝ) (ht : 0 ≤ t) : rr t ≤ t + 1 := by
  have h1 := rr_sq t
  have h2 := rr_pos t
  nlinarith

lemma rr_le' (t : ℝ) (ht : t ≤ 0) : rr t ≤ 1 - t := by
  have h1 := rr_sq t
  have h2 := rr_pos t
  nlinarith

lemma prod_one (t : ℝ) : (rr t - t) * (rr t + t) = 1 := by
  have h1 := rr_sq t
  nlinarith

lemma arsinh_eq (t : ℝ) : arsinh t = log (t + rr t) := rfl

lemma ar_lower (t : ℝ) : 1 - (rr t - t) ≤ arsinh t := by
  have hp : 0 < t + rr t := by linarith [rr_gt' t]
  have := Real.one_sub_inv_le_log_of_pos hp
  rw [arsinh_eq]
  have hinv : (t + rr t)⁻¹ = rr t - t := by
    apply inv_eq_of_mul_eq_one_right
    linarith [prod_one t]
  linarith

lemma ar_upper (t : ℝ) : arsinh t ≤ t + rr t - 1 := by
  have hp : 0 < t + rr t := by linarith [rr_gt' t]
  rw [arsinh_eq]
  exact Real.log_le_sub_one_of_pos hp

lemma hasDerivAt_rr (t : ℝ) : HasDerivAt rr (t / rr t) t := by
  have h1 : HasDerivAt (fun x : ℝ => 1 + x ^ 2) (2 * t) t := by
    have := (hasDerivAt_pow 2 t).const_add 1
    simpa using this
  have h2 := h1.sqrt (by positivity)
  have : 2 * t / (2 * √(1 + t ^ 2)) = t / rr t := by
    unfold rr; field_simp
  rw [this] at h2
  exact h2

lemma hasDerivAt_ff (t : ℝ) : HasDerivAt ff (gg t) t := by
  have h1 := ((hasDerivAt_arsinh t).pow 2).div_const 2
  have h2 := ((hasDerivAt_rr t).sub (hasDerivAt_id t)).const_mul 2
  have h3 := h1.sub h2
  have hr := rr_pos t
  refine HasDerivAt.congr_deriv (f := ff) h3 ?_
  unfold gg
  have : √(1 + t ^ 2) = rr t := rfl
  rw [this]
  field_simp
  ring

lemma gg_pos (t : ℝ) : 0 < gg t := by
  unfold gg
  apply div_pos _ (rr_pos t)
  linarith [ar_lower t, rr_gt t]

lemma ff_strictMono : StrictMono ff :=
  strictMono_of_deriv_pos fun t => by rw [(hasDerivAt_ff t).deriv]; exact gg_pos t

lemma ff_cont : Continuous ff := continuous_iff_continuousAt.2 fun t =>
  (hasDerivAt_ff t).continuousAt

lemma key_neg (t : ℝ) : rr t - 2 - t * arsinh t < 0 := by
  have hl := ar_lower t
  have hu := ar_upper t
  have hp := prod_one t
  have hr := rr_pos t
  rcases le_or_gt 0 t with ht | ht
  · have h1 := rr_le t ht
    have h2 : t * (rr t - t) < 1 := by nlinarith [rr_gt t]
    nlinarith
  · have h1 := rr_le' t ht.le
    have h2 : -t * (rr t + t) < 1 := by nlinarith [rr_gt' t]
    nlinarith

lemma hasDerivAt_gg (t : ℝ) :
    HasDerivAt gg ((rr t - 2 - t * arsinh t) / rr t ^ 3) t := by
  have h1 := (hasDerivAt_arsinh t).add (((hasDerivAt_rr t).sub (hasDerivAt_id t)).const_mul 2)
  have h2 := h1.div (hasDerivAt_rr t) (rr_pos t).ne'
  have hr := rr_pos t
  have hs := rr_sq t
  refine HasDerivAt.congr_deriv (f := gg) h2 ?_
  have : √(1 + t ^ 2) = rr t := rfl
  rw [this]
  field_simp
  simp only [Pi.add_apply, Pi.sub_apply, id]
  linear_combination (-2) * hs

lemma gg_strictAnti : StrictAnti gg :=
  strictAnti_of_deriv_neg fun t => by
    rw [(hasDerivAt_gg t).deriv]
    exact div_neg_of_neg_of_pos (key_neg t) (pow_pos (rr_pos t) 3)

lemma deriv_ff : deriv ff = gg := funext fun t => (hasDerivAt_ff t).deriv

lemma x_gg_le (x : ℝ) (hx : 1 ≤ x) : x * gg x ≤ log 3 + log x + 2 := by
  have hr := rr_pos x
  have hrx := rr_gt x
  have hle := rr_le x (by linarith)
  have hnum : 0 < arsinh x + 2 * (rr x - x) := by linarith [ar_lower x]
  have h1 : x * gg x ≤ arsinh x + 2 * (rr x - x) := by
    unfold gg
    rw [mul_div_assoc']
    rw [div_le_iff₀ hr]
    nlinarith
  have h2 : arsinh x ≤ log 3 + log x := by
    rw [arsinh_eq, ← Real.log_mul (by norm_num) (by linarith)]
    exact Real.log_le_log (by linarith) (by linarith)
  linarith

lemma log_le_ar (t : ℝ) (ht : 0 < t) : log t ≤ arsinh t := by
  rw [arsinh_eq]
  exact Real.log_le_log ht (by linarith [rr_pos t])

noncomputable def HH (t : ℝ) : ℝ := ∫ x in (0 : ℝ)..t, exp (ff x)

lemma hasDerivAt_HH (t : ℝ) : HasDerivAt HH (exp (ff t)) t :=
  ((continuous_exp.comp ff_cont).integral_hasStrictDerivAt 0 t).hasDerivAt

lemma HH_strictMono : StrictMono HH :=
  strictMono_of_deriv_pos fun t => by rw [(hasDerivAt_HH t).deriv]; exact exp_pos _

lemma HH_zero : HH 0 = 0 := by simp [HH]

lemma HH_cont : Continuous HH := continuous_iff_continuousAt.2 fun t =>
  (hasDerivAt_HH t).continuousAt

lemma ff_zero : ff 0 = -2 := by
  simp [ff, rr]

/-- slope lower bound for HH -/
lemma HH_slope (a b : ℝ) (hab : a < b) : (b - a) * exp (ff a) ≤ HH b - HH a := by
  obtain ⟨c, hc, hcd⟩ := exists_hasDerivAt_eq_slope HH (fun t => exp (ff t)) hab
    HH_cont.continuousOn (fun x _ => hasDerivAt_HH x)
  have : exp (ff a) ≤ exp (ff c) := exp_le_exp.2 (ff_strictMono.monotone hc.1.le)
  rw [hcd] at this
  rw [le_div_iff₀ (by linarith)] at this
  linarith

lemma ff_slope (a b : ℝ) (hab : a < b) : ff b - ff a ≤ (b - a) * gg a := by
  obtain ⟨c, hc, hcd⟩ := exists_hasDerivAt_eq_slope ff gg hab
    ff_cont.continuousOn (fun x _ => hasDerivAt_ff x)
  have : gg c ≤ gg a := gg_strictAnti.antitone hc.1.le
  rw [hcd] at this
  rw [div_le_iff₀ (by linarith)] at this
  linarith

lemma log7 : log 7 < 2 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  have h := Real.exp_one_gt_d9
  have : exp 2 = exp 1 * exp 1 := by rw [← Real.exp_add]; norm_num
  rw [this]
  nlinarith

lemma log3 : log 3 < 2 := by
  have := Real.log_lt_log (by norm_num : (0:ℝ) < 3) (by norm_num : (3:ℝ) < 7)
  linarith [log7]

lemma main_ineq (t : ℝ) (ht : 8 / 7 * exp 17 ≤ t) : exp (ff (3 / 2 * t)) ≤ HH t := by
  set x := 7 / 8 * t with hxdef
  have he : 1 ≤ exp 17 := Real.one_le_exp (by norm_num)
  have hx1 : exp 17 ≤ x := by rw [hxdef]; linarith
  have hxpos : 0 < x := by linarith
  have hlogx : 17 ≤ log x := by
    rw [← Real.log_exp 17]; exact Real.log_le_log (exp_pos _) hx1
  have hs1 := ff_slope x (3 / 2 * t) (by rw [hxdef]; nlinarith)
  have hxg := x_gg_le x (by linarith)
  have hgpos := gg_pos x
  have hb : (3 / 2 * t - x) * gg x = 5 / 7 * (x * gg x) := by rw [hxdef]; ring
  have hff : ff (3 / 2 * t) - ff x ≤ log (t / 8) := by
    have : log (t / 8) = log x - log 7 := by
      rw [show t / 8 = x / 7 by rw [hxdef]; ring]
      exact Real.log_div hxpos.ne' (by norm_num)
    rw [this]
    nlinarith [log3, log7]
  have hH := HH_slope x t (by rw [hxdef]; linarith)
  have hHx : 0 ≤ HH x := by
    rw [← HH_zero]; exact HH_strictMono.monotone hxpos.le
  have h8 : t - x = t / 8 := by rw [hxdef]; ring
  rw [h8] at hH
  have : exp (ff (3 / 2 * t)) ≤ t / 8 * exp (ff x) := by
    have h := exp_le_exp.2 (show ff (3 / 2 * t) ≤ log (t / 8) + ff x by linarith)
    rwa [Real.exp_add, Real.exp_log (by linarith)] at h
  linarith

lemma ff_tendsto : Tendsto ff atTop atTop := by
  have h : ∀ t, 1 ≤ t → log t - 5 / 2 ≤ ff t := by
    intro t ht
    have h1 := log_le_ar t (by linarith)
    have h2 := rr_le t (by linarith)
    unfold ff
    nlinarith [sq_nonneg (arsinh t - 1)]
  refine tendsto_atTop_mono' atTop ?_ (tendsto_atTop_add_const_right atTop (-5 / 2)
    Real.tendsto_log_atTop)
  filter_upwards [eventually_ge_atTop 1] with t ht
  have := h t ht
  linarith

lemma HH_ge (t : ℝ) (ht : 0 < t) : t * exp (-2) ≤ HH t := by
  have := HH_slope 0 t ht
  rw [HH_zero, ff_zero] at this
  linarith

lemma gg_tendsto : Tendsto gg atTop (𝓝 0) := by
  have hl : Tendsto (fun x : ℝ => log x ^ 1 / (1 * x + 0)) atTop (𝓝 0) :=
    Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have hc : Tendsto (fun x : ℝ => (log 3 + 2) * x⁻¹) atTop (𝓝 0) := by
    simpa using tendsto_inv_atTop_zero.const_mul (log 3 + 2)
  have hsum := hc.add hl
  rw [zero_add] at hsum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum ?_ ?_
  · exact Eventually.of_forall fun t => (gg_pos t).le
  · filter_upwards [eventually_ge_atTop 1] with x hx
    have h := x_gg_le x hx
    simp only [pow_one, one_mul, add_zero]
    have hx0 : 0 < x := by linarith
    rw [show (log 3 + 2) * x⁻¹ + log x / x = (log 3 + log x + 2) / x by field_simp; ring]
    rw [le_div_iff₀ hx0]
    linarith

lemma tgg_tendsto : Tendsto (fun t => t * gg t) atTop atTop := by
  refine tendsto_atTop_mono' atTop ?_ (Real.tendsto_log_atTop.atTop_div_const
    (by norm_num : (0:ℝ) < 2))
  filter_upwards [eventually_ge_atTop 1] with t ht
  have hr := rr_pos t
  have h2 := rr_le t (by linarith)
  have hl := log_le_ar t (by linarith)
  have har : 0 ≤ arsinh t := by
    have := Real.log_nonneg ht; linarith
  have hrt := rr_gt t
  unfold gg
  rw [mul_div_assoc', le_div_iff₀ hr]
  nlinarith

end W200S

open Filter Topology in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_313176.main) := by
  intro hall
  classical
  have hF : ∀ s : ℝ, 1 ≤ s → ∃ u, Real.exp (W200S.ff u) = s := by
    intro s hs
    obtain ⟨b, hb⟩ := (Filter.tendsto_atTop.1 ((Real.tendsto_exp_atTop.comp W200S.ff_tendsto)) s
      |>.and (eventually_ge_atTop (0:ℝ))).exists
    have h0 : Real.exp (W200S.ff 0) ≤ s := by
      rw [W200S.ff_zero]
      have : Real.exp (-2) ≤ 1 := by rw [Real.exp_le_one_iff]; norm_num
      linarith
    obtain ⟨u, _, hu⟩ := intermediate_value_Icc hb.2
      ((Real.continuous_exp.comp W200S.ff_cont).continuousOn) ⟨h0, hb.1⟩
    exact ⟨u, hu⟩
  have hH : ∀ s : ℝ, 1 ≤ s → ∃ u, W200S.HH u = s := by
    intro s hs
    have hpos : 0 < s * Real.exp 2 := by positivity
    have h1 := W200S.HH_ge (s * Real.exp 2) hpos
    rw [mul_assoc, ← Real.exp_add] at h1
    norm_num at h1
    obtain ⟨u, _, hu⟩ := intermediate_value_Icc hpos.le W200S.HH_cont.continuousOn
      ⟨by rw [W200S.HH_zero]; linarith, h1⟩
    exact ⟨u, hu⟩
  have := hall W200S.ff W200S.HH
    ((show StrictAnti (deriv W200S.ff) by
        rw [W200S.deriv_ff]; exact W200S.gg_strictAnti).strictConcaveOn_univ_of_deriv
        W200S.ff_cont)
    (fun t => (W200S.hasDerivAt_ff t).differentiableAt)
    (fun t => by rw [W200S.deriv_ff]; exact W200S.gg_pos t)
    (by rw [W200S.deriv_ff]; exact W200S.gg_tendsto)
    (by rw [W200S.deriv_ff]; exact W200S.tgg_tendsto)
    W200S.hasDerivAt_HH
    (fun s => if h : ∃ u, Real.exp (W200S.ff u) = s then h.choose else 0)
    (fun s => if h : ∃ u, W200S.HH u = s then h.choose else 0)
    (by
      filter_upwards [eventually_ge_atTop 1] with s hs
      rw [dif_pos (hF s hs)]
      exact (hF s hs).choose_spec)
    (by
      filter_upwards [eventually_ge_atTop 1] with s hs
      rw [dif_pos (hH s hs)]
      exact (hH s hs).choose_spec)
  set T : ℝ := 8 / 7 * Real.exp 17
  have hev := this.eventually (lt_mem_nhds (show (5 / 6 : ℝ) < 1 by norm_num))
  obtain ⟨s, hs1, hsT, hsr⟩ := ((eventually_ge_atTop 1).and
    ((eventually_gt_atTop (W200S.HH T)).and hev)).exists
  rw [dif_pos (hF s hs1), dif_pos (hH s hs1)] at hsr
  set u := (hF s hs1).choose
  set t := (hH s hs1).choose
  have hu : Real.exp (W200S.ff u) = s := (hF s hs1).choose_spec
  have ht : W200S.HH t = s := (hH s hs1).choose_spec
  have htT : T ≤ t := by
    by_contra hlt
    push Not at hlt
    have := W200S.HH_strictMono hlt
    linarith
  have hmain := W200S.main_ineq t htT
  rw [ht, ← hu, Real.exp_le_exp] at hmain
  have hle : 3 / 2 * t ≤ u := W200S.ff_strictMono.le_iff_le.1 hmain
  have hTpos : 0 < T := by positivity
  have htpos : 0 < t := by linarith
  have hupos : 0 < u := by linarith
  rw [lt_div_iff₀ hupos] at hsr
  linarith
