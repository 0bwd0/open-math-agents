import OMAStatements.S_mo_435068

open Set Topology

private lemma hasDerivAt_of_within_Icc {f : ℝ → ℝ} {f' : ℝ} {x : ℝ}
    (hx : x ∈ Ioo (-1 : ℝ) 1) (hf : HasDerivWithinAt f f' (Icc (-1 : ℝ) 1) x) :
    HasDerivAt f f' x :=
  hf.hasDerivAt (Icc_mem_nhds hx.1 hx.2)

private lemma eq_of_hasDerivWithinAt_zero_Icc {f : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Icc (-1 : ℝ) 1))
    (hf_deriv : ∀ x ∈ Ioo (-1 : ℝ) 1, HasDerivAt f 0 x)
    {a b : ℝ} (ha : a ∈ Icc (-1 : ℝ) 1) (hb : b ∈ Icc (-1 : ℝ) 1) :
    f a = f b := by
  rcases lt_trichotomy a b with hab | rfl | hba
  · have hsub : Icc a b ⊆ Icc (-1 : ℝ) 1 := Icc_subset_Icc ha.1 hb.2
    obtain ⟨c, _, hslope⟩ := exists_hasDerivAt_eq_slope f (fun _ => 0) hab
      (hf_cont.mono hsub) (fun x hx => hf_deriv x (Ioo_subset_Ioo ha.1 hb.2 hx))
    have h0 : (f b - f a) / (b - a) = 0 := hslope.symm
    have hne : b - a ≠ 0 := sub_ne_zero.mpr hab.ne'
    linarith [div_eq_zero_iff.mp h0 |>.resolve_right hne]
  · rfl
  · have hsub : Icc b a ⊆ Icc (-1 : ℝ) 1 := Icc_subset_Icc hb.1 ha.2
    obtain ⟨c, _, hslope⟩ := exists_hasDerivAt_eq_slope f (fun _ => 0) hba
      (hf_cont.mono hsub) (fun x hx => hf_deriv x (Ioo_subset_Ioo hb.1 ha.2 hx))
    have h0 : (f a - f b) / (a - b) = 0 := hslope.symm
    have hne : a - b ≠ 0 := sub_ne_zero.mpr hba.ne'
    linarith [div_eq_zero_iff.mp h0 |>.resolve_right hne]

private lemma pos_near_left {df : ℝ → ℝ}
    (hcont : ContinuousWithinAt df (Icc (-1 : ℝ) 1) (-1))
    (hpos : 0 < df (-1)) :
    ∃ x₀ ∈ Ioo (-1 : ℝ) 1, ∀ x ∈ Icc (-1 : ℝ) x₀, 0 < df x := by
  have hev : ∀ᶠ x in 𝓝[Icc (-1 : ℝ) 1] (-1 : ℝ), 0 < df x :=
    hcont.eventually (Ioi_mem_nhds hpos)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨r, hr, hball⟩ := hev
  refine ⟨min (1 / 2 : ℝ) (-1 + r / 2), ⟨lt_min (by norm_num) (by linarith),
    lt_of_le_of_lt (min_le_left _ _) (by norm_num)⟩, fun x hx => hball ?_ ?_⟩
  · rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hx.1)]
    have hx2 : x ≤ -1 + r / 2 := hx.2.trans (min_le_right _ _)
    linarith
  · exact ⟨hx.1, hx.2.trans (le_trans (min_le_left _ _) (by norm_num))⟩

private lemma pos_near_right {df : ℝ → ℝ}
    (hcont : ContinuousWithinAt df (Icc (-1 : ℝ) 1) 1)
    (hpos : 0 < df 1) :
    ∃ x₀ ∈ Ioo (-1 : ℝ) 1, ∀ x ∈ Icc x₀ (1 : ℝ), 0 < df x := by
  have hev : ∀ᶠ x in 𝓝[Icc (-1 : ℝ) 1] (1 : ℝ), 0 < df x :=
    hcont.eventually (Ioi_mem_nhds hpos)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨r, hr, hball⟩ := hev
  refine ⟨max (-1 / 2 : ℝ) (1 - r / 2), ⟨lt_of_lt_of_le (by norm_num) (le_max_left _ _),
    max_lt (by norm_num) (by linarith)⟩, fun x hx => hball ?_ ?_⟩
  · rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hx.2)]
    have hx1 : 1 - r / 2 ≤ x := (le_max_right _ _).trans hx.1
    linarith
  · exact ⟨le_trans (by norm_num) (le_trans (le_max_left _ _) hx.1), hx.2⟩

theorem OMA.solution : type_of% @OMA.S_mo_435068.main := by
  refine ⟨1, one_pos, fun ε hε _ u du v dv hum1 hu1 hvm1 hv1 hu_pos hderiv => ?_⟩
  have hε2 : 0 < ε ^ 2 := sq_pos_of_pos hε
  have hu_cont : ContinuousOn u (Icc (-1 : ℝ) 1) := fun x hx => (hderiv x hx).1.continuousWithinAt
  have hdu_cont : ContinuousOn du (Icc (-1 : ℝ) 1) :=
    fun x hx => (hderiv x hx).2.1.continuousWithinAt
  have hv_cont : ContinuousOn v (Icc (-1 : ℝ) 1) :=
    fun x hx => (hderiv x hx).2.2.1.continuousWithinAt
  have hdv_cont : ContinuousOn dv (Icc (-1 : ℝ) 1) :=
    fun x hx => (hderiv x hx).2.2.2.continuousWithinAt
  -- Step 1: u ≤ 1 on [-1, 1]
  have hu_le_one : ∀ x ∈ Icc (-1 : ℝ) 1, u x ≤ 1 := by
    obtain ⟨xm, hxm_mem, hxm_max⟩ := isCompact_Icc.exists_isMaxOn ⟨(0 : ℝ), by norm_num⟩ hu_cont
    have hu0 : 0 < u 0 := hu_pos 0 (by norm_num)
    have huxm_pos : 0 < u xm := lt_of_lt_of_le hu0 (hxm_max (by norm_num))
    have hxm_ne_m1 : xm ≠ -1 := fun h => by subst h; linarith
    have hxm_ne_1 : xm ≠ 1 := fun h => by subst h; linarith
    have hxm_oo : xm ∈ Ioo (-1 : ℝ) 1 :=
      ⟨lt_of_le_of_ne hxm_mem.1 hxm_ne_m1.symm, lt_of_le_of_ne hxm_mem.2 hxm_ne_1⟩
    have hdu_xm : du xm = 0 :=
      (hxm_max.isLocalMax (Icc_mem_nhds hxm_oo.1 hxm_oo.2)).hasDerivAt_eq_zero
        (hasDerivAt_of_within_Icc hxm_oo (hderiv xm hxm_mem).1)
    by_contra hnot
    push Not at hnot
    obtain ⟨x_bad, hx_bad, hbad⟩ := hnot
    have h1_lt_xm : 1 < u xm := lt_of_lt_of_le hbad (hxm_max hx_bad)
    have hdu'_pos : 0 < u xm * (u xm ^ 2 - 1) / ε ^ 2 := by
      have : 0 < u xm ^ 2 - 1 := by nlinarith
      exact div_pos (mul_pos huxm_pos this) hε2
    have hdu_deriv : HasDerivAt du (u xm * (u xm ^ 2 - 1) / ε ^ 2) xm :=
      hasDerivAt_of_within_Icc hxm_oo (hderiv xm hxm_mem).2.1
    have ht : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t⁻¹ • (du (xm + t) - du xm) :=
      hdu_deriv.tendsto_slope_zero_right.eventually (Ioi_mem_nhds hdu'_pos)
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at ht
    obtain ⟨r, hr, hball⟩ := ht
    let z := min ((xm + 1) / 2) (xm + r / 2)
    have hz_gt : xm < z := lt_min (by linarith [hxm_oo.2]) (by linarith)
    have hz_lt1 : z < 1 := lt_of_le_of_lt (min_le_left _ _) (by linarith [hxm_oo.2])
    have hz_mem : z ∈ Icc (-1 : ℝ) 1 := ⟨le_of_lt (lt_trans hxm_oo.1 hz_gt), le_of_lt hz_lt1⟩
    have hsub_xmz : Icc xm z ⊆ Icc (-1 : ℝ) 1 := Icc_subset_Icc hxm_mem.1 hz_mem.2
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope u du hz_gt (hu_cont.mono hsub_xmz)
      (fun w hw => hasDerivAt_of_within_Icc (Ioo_subset_Ioo hxm_mem.1 hz_mem.2 hw)
        (hderiv w (hsub_xmz (Ioo_subset_Icc_self hw))).1)
    have hc_dist : dist (c - xm) 0 < r := by
      rw [Real.dist_eq, sub_zero, abs_of_pos (sub_pos.mpr hc.1)]
      have hc2 : c < xm + r / 2 := lt_of_lt_of_le hc.2 (min_le_right _ _)
      linarith
    have hslope_c := hball hc_dist (sub_pos.mpr hc.1)
    have hdu_c_pos : 0 < du c := by
      have hc1 : 0 < c - xm := sub_pos.mpr hc.1
      have hdiv : 0 < (c - xm)⁻¹ * (du c - du xm) := by
        simpa [smul_eq_mul, add_sub_cancel] using hslope_c
      rw [hdu_xm, sub_zero] at hdiv
      exact (mul_pos_iff_of_pos_left (inv_pos.mpr hc1)).mp hdiv
    have huz_gt : u xm < u z := by
      have : 0 < (u z - u xm) / (z - xm) := by linarith
      exact sub_pos.mp ((div_pos_iff_of_pos_right (sub_pos.mpr hz_gt)).mp this)
    exact not_lt_of_ge (hxm_max hz_mem) huz_gt
  have hu_nonneg : ∀ x ∈ Icc (-1 : ℝ) 1, 0 ≤ u x := by
    intro x hx
    rcases eq_or_lt_of_le hx.1 with rfl | hx1
    · exact le_of_eq hum1.symm
    · rcases eq_or_lt_of_le hx.2 with rfl | hx2
      · exact le_of_eq hu1.symm
      · exact le_of_lt (hu_pos x ⟨hx1, hx2⟩)
  -- Step 2: Energy identity E(x) = du(x)^2 - (u(x)^2 - 1)^2 / (2 ε^2) is constant
  let E : ℝ → ℝ := fun x => du x ^ 2 - (u x ^ 2 - 1) ^ 2 / (2 * ε ^ 2)
  have hE_cont : ContinuousOn E (Icc (-1 : ℝ) 1) := by
    refine (hdu_cont.pow 2).sub (((hu_cont.pow 2).sub continuousOn_const).pow 2 |>.div_const _)
  have hE_deriv : ∀ x ∈ Ioo (-1 : ℝ) 1, HasDerivAt E 0 x := by
    intro x hx
    have hxm : x ∈ Icc (-1 : ℝ) 1 := Ioo_subset_Icc_self hx
    have hdux := hasDerivAt_of_within_Icc hx (hderiv x hxm).1
    have hdu2x := hasDerivAt_of_within_Icc hx (hderiv x hxm).2.1
    have h1 := hdu2x.fun_pow 2
    have h2 := (((hdux.fun_pow 2).sub_const 1).fun_pow 2).div_const (2 * ε ^ 2)
    exact (h1.fun_sub h2).congr_deriv (by norm_num; ring)
  have hE_m1_0 : E (-1) = E 0 :=
    eq_of_hasDerivWithinAt_zero_Icc hE_cont hE_deriv (by norm_num) (by norm_num)
  have hE_1_0 : E 1 = E 0 :=
    eq_of_hasDerivWithinAt_zero_Icc hE_cont hE_deriv (by norm_num) (by norm_num)
  have hu0_pos : 0 < u 0 := hu_pos 0 (by norm_num)
  have hu0_le : u 0 ≤ 1 := hu_le_one 0 (by norm_num)
  have hu0_sq : 0 < u 0 ^ 2 := sq_pos_of_pos hu0_pos
  have hu0_sq_le : u 0 ^ 2 ≤ 1 := by nlinarith
  have hE_term_pos : 0 < u 0 ^ 2 * (2 - u 0 ^ 2) / (2 * ε ^ 2) :=
    div_pos (mul_pos hu0_sq (by linarith)) (by positivity)
  have hdu_m1_ne : du (-1) ≠ 0 := by
    intro h0
    dsimp [E] at hE_m1_0
    rw [h0, hum1] at hE_m1_0
    have hdiff : (0 ^ 2 - (0 ^ 2 - 1) ^ 2 / (2 * ε ^ 2)) -
        (du 0 ^ 2 - (u 0 ^ 2 - 1) ^ 2 / (2 * ε ^ 2)) =
        -(du 0 ^ 2 + u 0 ^ 2 * (2 - u 0 ^ 2) / (2 * ε ^ 2)) := by ring
    have hsq : 0 ≤ du 0 ^ 2 := sq_nonneg _
    linarith
  have hdu_1_ne : du 1 ≠ 0 := by
    intro h0
    dsimp [E] at hE_1_0
    rw [h0, hu1] at hE_1_0
    have hdiff : (0 ^ 2 - (0 ^ 2 - 1) ^ 2 / (2 * ε ^ 2)) -
        (du 0 ^ 2 - (u 0 ^ 2 - 1) ^ 2 / (2 * ε ^ 2)) =
        -(du 0 ^ 2 + u 0 ^ 2 * (2 - u 0 ^ 2) / (2 * ε ^ 2)) := by ring
    have hsq : 0 ≤ du 0 ^ 2 := sq_nonneg _
    linarith
  have hdu_m1_pos : 0 < du (-1) := by
    refine lt_of_le_of_ne ?_ hdu_m1_ne.symm
    by_contra hlt
    push Not at hlt
    obtain ⟨x0, hx0, hneg⟩ := pos_near_left
      (hdu_cont (-1) (by norm_num)).neg (by show 0 < -du (-1); linarith)
    have hsub : Icc (-1 : ℝ) x0 ⊆ Icc (-1 : ℝ) 1 := Icc_subset_Icc_right hx0.2.le
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope u du hx0.1 (hu_cont.mono hsub)
      (fun w hw => hasDerivAt_of_within_Icc (Ioo_subset_Ioo_right hx0.2.le hw)
        (hderiv w (hsub (Ioo_subset_Icc_self hw))).1)
    have hdu_c : du c < 0 := by
      have : 0 < -du c := hneg c (Ioo_subset_Icc_self hc)
      linarith
    have hux0_neg : u x0 < 0 := by
      have h1 : (u x0 - u (-1)) / (x0 - -1) < 0 := by linarith
      rw [hum1, sub_zero] at h1
      exact (div_neg_iff.mp h1).elim (fun h => by linarith [hx0.1, h.2]) (fun h => h.1)
    linarith [hu_pos x0 hx0]
  have hdu_1_neg : du 1 < 0 := by
    refine lt_of_le_of_ne ?_ hdu_1_ne
    by_contra hlt
    push Not at hlt
    obtain ⟨x0, hx0, hpos⟩ := pos_near_right (hdu_cont 1 (by norm_num)) hlt
    have hsub : Icc x0 (1 : ℝ) ⊆ Icc (-1 : ℝ) 1 := Icc_subset_Icc_left hx0.1.le
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope u du hx0.2 (hu_cont.mono hsub)
      (fun w hw => hasDerivAt_of_within_Icc (Ioo_subset_Ioo_left hx0.1.le hw)
        (hderiv w (hsub (Ioo_subset_Icc_self hw))).1)
    have hdu_c : 0 < du c := hpos c (Ioo_subset_Icc_self hc)
    have hux0_neg : u x0 < 0 := by
      have h1 : 0 < (u 1 - u x0) / (1 - x0) := by linarith
      rw [hu1, zero_sub] at h1
      have : 0 < -u x0 := (div_pos_iff_of_pos_right (sub_pos.mpr hx0.2)).mp h1
      linarith
    linarith [hu_pos x0 hx0]
  -- Step 3: Define w and dw
  let w : ℝ → ℝ := fun x => du (-1) * v x + du x
  let dw : ℝ → ℝ := fun x => du (-1) * dv x + u x * (u x ^ 2 - 1) / ε ^ 2
  have hw_cont : ContinuousOn w (Icc (-1 : ℝ) 1) :=
    (continuousOn_const.mul hv_cont).add hdu_cont
  have hdw_cont : ContinuousOn dw (Icc (-1 : ℝ) 1) :=
    (continuousOn_const.mul hdv_cont).add
      ((hu_cont.mul ((hu_cont.pow 2).sub continuousOn_const)).div_const _)
  have hw_deriv : ∀ x ∈ Ioo (-1 : ℝ) 1, HasDerivAt w (dw x) x := by
    intro x hx
    have hxm := Ioo_subset_Icc_self hx
    have hvx := hasDerivAt_of_within_Icc hx (hderiv x hxm).2.2.1
    have hdux := hasDerivAt_of_within_Icc hx (hderiv x hxm).2.1
    exact (hvx.const_mul (du (-1))).fun_add hdux
  have hdw_deriv : ∀ x ∈ Ioo (-1 : ℝ) 1, HasDerivAt dw ((3 * u x ^ 2 - 1) * w x / ε ^ 2) x := by
    intro x hx
    have hxm := Ioo_subset_Icc_self hx
    have hux := hasDerivAt_of_within_Icc hx (hderiv x hxm).1
    have hdvx := hasDerivAt_of_within_Icc hx (hderiv x hxm).2.2.2
    have h1 := hdvx.const_mul (du (-1))
    have h2 := (hux.fun_mul ((hux.fun_pow 2).sub_const 1)).div_const (ε ^ 2)
    exact (h1.fun_add h2).congr_deriv (by dsimp [w]; norm_num; ring)
  have hwm1 : w (-1) = 0 := by simp [w, hvm1]
  have hw1 : w 1 < 0 := by simp [w, hv1, hdu_1_neg]
  have hdwm1 : dw (-1) = du (-1) * dv (-1) := by simp [dw, hum1]
  -- Step 4: Rule out dv (-1) ≥ 0
  by_contra hnot
  push Not at hnot
  rcases eq_or_lt_of_le hnot with hdv0 | hdv_pos
  · -- Case dv (-1) = 0: energy monotonicity on exp(-C x) * (w^2 + dw^2)
    have hdwm1_0 : dw (-1) = 0 := by rw [hdwm1, ← hdv0, mul_zero]
    let C : ℝ := 1 + 2 / ε ^ 2
    let g : ℝ → ℝ := fun x => Real.exp (-C * x) * (w x ^ 2 + dw x ^ 2)
    have hg_cont : ContinuousOn g (Icc (-1 : ℝ) 1) :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
        ((hw_cont.pow 2).add (hdw_cont.pow 2))
    have hg_nonpos : ∀ x ∈ Ioo (-1 : ℝ) 1,
        ∃ g', HasDerivAt g g' x ∧ g' ≤ 0 := by
      intro x hx
      have hxm := Ioo_subset_Icc_self hx
      have hexp : HasDerivAt (fun t => Real.exp (-C * t)) (-C * Real.exp (-C * x)) x := by
        simpa [mul_comm] using ((hasDerivAt_id x).const_mul (-C)).exp
      have hquad : HasDerivAt (fun t => w t ^ 2 + dw t ^ 2)
          (2 * w x * dw x + 2 * dw x * ((3 * u x ^ 2 - 1) * w x / ε ^ 2)) x :=
        (((hw_deriv x hx).fun_pow 2).fun_add ((hdw_deriv x hx).fun_pow 2)).congr_deriv
          (by norm_num)
      refine ⟨_, hexp.fun_mul hquad, ?_⟩
      have hexp_pos : 0 ≤ Real.exp (-C * x) := (Real.exp_pos _).le
      have hux0 : 0 ≤ u x := hu_nonneg x hxm
      have hux1 : u x ≤ 1 := hu_le_one x hxm
      have hu_bnd1 : -2 ≤ 3 * u x ^ 2 - 1 := by nlinarith
      have hu_bnd2 : 3 * u x ^ 2 - 1 ≤ 2 := by nlinarith
      let a := 1 + (3 * u x ^ 2 - 1) / ε ^ 2
      have ha_le : a ≤ C := by
        dsimp [a, C]
        have : (3 * u x ^ 2 - 1) / ε ^ 2 ≤ 2 / ε ^ 2 := div_le_div_of_nonneg_right hu_bnd2 hε2.le
        linarith
      have ha_ge : -C ≤ a := by
        dsimp [a, C]
        have hdiv : (-2 : ℝ) / ε ^ 2 ≤ (3 * u x ^ 2 - 1) / ε ^ 2 :=
          div_le_div_of_nonneg_right hu_bnd1 hε2.le
        have hneg : -(2 / ε ^ 2) = (-2 : ℝ) / ε ^ 2 := by ring
        linarith
      have hineq : 2 * a * w x * dw x ≤ C * (w x ^ 2 + dw x ^ 2) := by
        have h1 : 0 ≤ (C - a) * (w x + dw x) ^ 2 := mul_nonneg (sub_nonneg.mpr ha_le) (sq_nonneg _)
        have h2 : 0 ≤ (C + a) * (w x - dw x) ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
        linarith
      have hid : -C * Real.exp (-C * x) * (w x ^ 2 + dw x ^ 2) +
          Real.exp (-C * x) * (2 * w x * dw x + 2 * dw x * ((3 * u x ^ 2 - 1) * w x / ε ^ 2)) =
          Real.exp (-C * x) * (2 * a * w x * dw x - C * (w x ^ 2 + dw x ^ 2)) := by
        dsimp [a]; ring
      rw [hid]
      exact mul_nonpos_of_nonneg_of_nonpos hexp_pos (sub_nonpos.mpr hineq)
    choose g' hg'_deriv hg'_le using fun x (hx : x ∈ Ioo (-1 : ℝ) 1) => hg_nonpos x hx
    let G' : ℝ → ℝ := fun x => if hx : x ∈ Ioo (-1 : ℝ) 1 then g' x hx else 0
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g G' (by norm_num : (-1 : ℝ) < 1)
      hg_cont (fun x hx => by simp only [G', dif_pos hx]; exact hg'_deriv x hx)
    have hG'_le : G' c ≤ 0 := by simp only [G', dif_pos hc]; exact hg'_le c hc
    have hgm1 : g (-1) = 0 := by simp [g, hwm1, hdwm1_0]
    have hg1_pos : 0 < g 1 := by
      dsimp [g]
      have : 0 < w 1 ^ 2 + dw 1 ^ 2 := add_pos_of_pos_of_nonneg (sq_pos_of_neg hw1) (sq_nonneg _)
      exact mul_pos (Real.exp_pos _) this
    have hslope_pos : 0 < (g 1 - g (-1)) / (1 - -1) := by
      rw [hgm1, sub_zero]
      exact div_pos hg1_pos (by norm_num)
    linarith
  · -- Case 0 < dv (-1): first zero c of w and Sturm comparison Q = dw * u - w * du
    have hdw_m1_pos : 0 < dw (-1) := by rw [hdwm1]; exact mul_pos hdu_m1_pos hdv_pos
    obtain ⟨x0, hx0, hdw_near⟩ := pos_near_left (hdw_cont (-1) (by norm_num)) hdw_m1_pos
    have hw_pos_on_x0 : ∀ x ∈ Ioc (-1 : ℝ) x0, 0 < w x := by
      intro x hx
      have hsub : Icc (-1 : ℝ) x ⊆ Icc (-1 : ℝ) 1 :=
        Icc_subset_Icc_right (hx.2.trans hx0.2.le)
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope w dw hx.1 (hw_cont.mono hsub)
        (fun t ht => hw_deriv t (Ioo_subset_Ioo_right (hx.2.trans hx0.2.le) ht))
      have hdw_c : 0 < dw c := hdw_near c ⟨hc.1.le, hc.2.le.trans hx.2⟩
      have hdiv : 0 < (w x - w (-1)) / (x - -1) := by linarith
      rw [hwm1, sub_zero] at hdiv
      exact (div_pos_iff_of_pos_right (sub_pos.mpr hx.1)).mp hdiv
    have hwx0_pos : 0 < w x0 := hw_pos_on_x0 x0 ⟨hx0.1, le_rfl⟩
    let S : Set ℝ := {x ∈ Icc x0 1 | w x ≤ 0}
    have hS_ne : S.Nonempty := ⟨1, ⟨hx0.2.le, le_rfl⟩, hw1.le⟩
    have hS_bdd : BddBelow S := ⟨x0, fun x hx => hx.1.1⟩
    have hw_cont_x0 : ContinuousOn w (Icc x0 1) := hw_cont.mono (Icc_subset_Icc_left hx0.1.le)
    have hS_closed : IsClosed S :=
      hw_cont_x0.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
    let c := sInf S
    have hc_mem : c ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
    have hxc_le1 : c ≤ 1 := hc_mem.1.2
    have hwc_le0 : w c ≤ 0 := hc_mem.2
    have hx0_lt_c : x0 < c := by
      refine lt_of_le_of_ne hc_mem.1.1 (fun h => ?_)
      rw [← h] at hwc_le0
      linarith
    have hw_pos_before_c : ∀ x ∈ Ioo (-1 : ℝ) c, 0 < w x := by
      intro x hx
      rcases le_or_gt x x0 with hx_le | hx_gt
      · exact hw_pos_on_x0 x ⟨hx.1, hx_le⟩
      · by_contra hle
        push Not at hle
        have hxS : x ∈ S := ⟨⟨hx_gt.le, hx.2.le.trans hxc_le1⟩, hle⟩
        exact not_lt_of_ge (csInf_le hS_bdd hxS) hx.2
    have hsub_c : Ioo (-1 : ℝ) c ⊆ Icc (-1 : ℝ) 1 := Ioo_subset_Icc_self.trans (Icc_subset_Icc_right hxc_le1)
    have hc_lt1 : c < 1 := by
      refine lt_of_le_of_ne hxc_le1 (fun h => ?_)
      have hwc_ge0 : 0 ≤ w c := by
        have hlim : Filter.Tendsto w (𝓝[Ioo (-1 : ℝ) c] c) (𝓝 (w c)) :=
          (hw_cont c (Icc_subset_Icc_left hx0.1.le hc_mem.1)).mono_left (nhdsWithin_mono c hsub_c)
        have hev : ∀ᶠ x in 𝓝[Ioo (-1 : ℝ) c] c, 0 ≤ w x :=
          eventually_nhdsWithin_of_forall fun x hx => (hw_pos_before_c x hx).le
        have : (𝓝[Ioo (-1 : ℝ) c] c).NeBot := by
          rw [← mem_closure_iff_nhdsWithin_neBot,
            closure_Ioo (ne_of_lt (lt_trans hx0.1 hx0_lt_c))]
          exact ⟨(lt_trans hx0.1 hx0_lt_c).le, le_rfl⟩
        exact ge_of_tendsto hlim hev
      rw [h] at hwc_ge0
      linarith
    have hc_oo : c ∈ Ioo (-1 : ℝ) 1 := ⟨lt_trans hx0.1 hx0_lt_c, hc_lt1⟩
    have hwc_eq0 : w c = 0 := by
      refine le_antisymm hwc_le0 ?_
      have hlim : Filter.Tendsto w (𝓝[Ioo (-1 : ℝ) c] c) (𝓝 (w c)) :=
        (hw_cont c (Ioo_subset_Icc_self hc_oo)).mono_left (nhdsWithin_mono c hsub_c)
      have hev : ∀ᶠ x in 𝓝[Ioo (-1 : ℝ) c] c, 0 ≤ w x :=
        eventually_nhdsWithin_of_forall fun x hx => (hw_pos_before_c x hx).le
      have : (𝓝[Ioo (-1 : ℝ) c] c).NeBot := by
        rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo (ne_of_lt hc_oo.1)]
        exact ⟨hc_oo.1.le, le_rfl⟩
      exact ge_of_tendsto hlim hev
    have hdwc_le0 : dw c ≤ 0 := by
      by_contra hdw_pos
      push Not at hdw_pos
      have hcont_dw_c : ContinuousAt dw c := (hdw_deriv c hc_oo).continuousAt
      have hev := hcont_dw_c.eventually (Ioi_mem_nhds hdw_pos)
      rw [Metric.eventually_nhds_iff] at hev
      obtain ⟨r, hr, hball⟩ := hev
      let y' := max ((x0 + c) / 2) (c - r / 2)
      have hy'_lt : y' < c := max_lt (by linarith) (by linarith)
      have hy'_gt : -1 < y' := lt_of_lt_of_le (by linarith [hx0.1, hx0_lt_c]) (le_max_left _ _)
      have hsub : Icc y' c ⊆ Icc (-1 : ℝ) 1 := Icc_subset_Icc hy'_gt.le hc_oo.2.le
      obtain ⟨z, hz, hslope⟩ := exists_hasDerivAt_eq_slope w dw hy'_lt (hw_cont.mono hsub)
        (fun t ht => hw_deriv t (Ioo_subset_Ioo hy'_gt.le hc_oo.2.le ht))
      have hz_dist : dist z c < r := by
        rw [Real.dist_eq, abs_sub_comm, abs_of_pos (sub_pos.mpr hz.2)]
        have hz1 : c - r / 2 < z := lt_of_le_of_lt (le_max_right _ _) hz.1
        linarith
      have hdw_z : 0 < dw z := hball hz_dist
      have hwy' : w y' < 0 := by
        have h1 : 0 < (w c - w y') / (c - y') := by linarith
        rw [hwc_eq0, zero_sub] at h1
        have : 0 < -w y' := (div_pos_iff_of_pos_right (sub_pos.mpr hy'_lt)).mp h1
        linarith
      linarith [hw_pos_before_c y' ⟨hy'_gt, hy'_lt⟩]
    -- Sturm comparison Q = dw * u - w * du on [-1, c]
    let Q : ℝ → ℝ := fun x => dw x * u x - w x * du x
    have hQ_cont : ContinuousOn Q (Icc (-1 : ℝ) c) :=
      ((hdw_cont.mul hu_cont).sub (hw_cont.mul hdu_cont)).mono (Icc_subset_Icc_right hc_oo.2.le)
    have hQ_deriv : ∀ x ∈ Ioo (-1 : ℝ) c, HasDerivAt Q (2 * u x ^ 3 * w x / ε ^ 2) x := by
      intro x hx
      have hx1 : x ∈ Ioo (-1 : ℝ) 1 := Ioo_subset_Ioo_right hc_oo.2.le hx
      have hxm := Ioo_subset_Icc_self hx1
      have hux := hasDerivAt_of_within_Icc hx1 (hderiv x hxm).1
      have hdux := hasDerivAt_of_within_Icc hx1 (hderiv x hxm).2.1
      have hwx := hw_deriv x hx1
      have hdwx := hdw_deriv x hx1
      exact ((hdwx.fun_mul hux).fun_sub (hwx.fun_mul hdux)).congr_deriv (by ring)
    obtain ⟨z, hz, hslope⟩ := exists_hasDerivAt_eq_slope Q (fun x => 2 * u x ^ 3 * w x / ε ^ 2)
      hc_oo.1 hQ_cont hQ_deriv
    have hz1 : z ∈ Ioo (-1 : ℝ) 1 := Ioo_subset_Ioo_right hc_oo.2.le hz
    have hQ'_pos : 0 < 2 * u z ^ 3 * w z / ε ^ 2 :=
      div_pos (mul_pos (mul_pos two_pos (pow_pos (hu_pos z hz1) 3)) (hw_pos_before_c z hz)) hε2
    have hQm1 : Q (-1) = 0 := by simp [Q, hum1, hwm1]
    have hQc_pos : 0 < Q c := by
      have : 0 < (Q c - Q (-1)) / (c - -1) := by linarith
      rw [hQm1, sub_zero] at this
      exact (div_pos_iff_of_pos_right (sub_pos.mpr hc_oo.1)).mp this
    have hQc_le0 : Q c ≤ 0 := by
      dsimp [Q]
      rw [hwc_eq0, zero_mul, sub_zero]
      exact mul_nonpos_of_nonpos_of_nonneg hdwc_le0 (hu_pos c hc_oo).le
    linarith
