import OMAStatements.S_mo_172825
import Mathlib

open Set Filter Topology

private lemma hasDerivAt_neg_div {u : ℝ → ℝ} {r : ℝ}
    (hu : DifferentiableAt ℝ u r) (hu' : DifferentiableAt ℝ (deriv u) r) (hne : u r ≠ 0) :
    HasDerivAt (fun t => -(deriv u t / u t))
      (-deriv (deriv u) r / u r + (-(deriv u r / u r)) ^ 2) r := by
  have heq : -((deriv (deriv u) r * u r - deriv u r * deriv u r) / u r ^ 2) =
      -deriv (deriv u) r / u r + (-(deriv u r / u r)) ^ 2 := by
    field_simp [hne]
    ring
  rw [← heq]
  exact (hu'.hasDerivAt.div hu.hasDerivAt hne).neg

private lemma inv_sum_deriv_le {a b da db : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hda : a * b / 2 ≤ da) (hdb : a ^ 2 / 2 ≤ db) :
    -da / a ^ 2 + -db / b ^ 2 ≤ -1 / 2 := by
  have h1 : -da / a ^ 2 ≤ -(b / (2 * a)) := by
    have ha2 : 0 < a ^ 2 := sq_pos_of_pos ha
    rw [div_le_iff₀ ha2]
    have : -(b / (2 * a)) * a ^ 2 = -(a * b / 2) := by field_simp [ha.ne']
    linarith
  have h2 : -db / b ^ 2 ≤ -(a ^ 2 / (2 * b ^ 2)) := by
    have hb2 : 0 < b ^ 2 := sq_pos_of_pos hb
    rw [div_le_iff₀ hb2]
    have : -(a ^ 2 / (2 * b ^ 2)) * b ^ 2 = -(a ^ 2 / 2) := by field_simp [hb.ne']
    linarith
  have h3 : 1 ≤ b / a + a ^ 2 / b ^ 2 := by
    by_cases hab : a ≤ b
    · have hba : 1 ≤ b / a := (one_le_div ha).mpr hab
      have hpos : 0 ≤ a ^ 2 / b ^ 2 := by positivity
      linarith
    · push Not at hab
      have hab2 : b ^ 2 ≤ a ^ 2 := by nlinarith
      have hsq : 1 ≤ a ^ 2 / b ^ 2 := (one_le_div (sq_pos_of_pos hb)).mpr hab2
      have hpos : 0 ≤ b / a := by positivity
      linarith
  have h4 : b / (2 * a) + a ^ 2 / (2 * b ^ 2) = (b / a + a ^ 2 / b ^ 2) / 2 := by
    ring
  linarith

theorem OMA.solution : type_of% @OMA.S_mo_172825.main := by
  intro ε δ C R hε _hδ
  rintro ⟨u, w, hdiff, hne, hineq1, hineq2, hbigO, _⟩
  obtain ⟨M, hM, hEv⟩ := Asymptotics.isBigO_iff'.mp hbigO
  obtain ⟨R_big, hR_big⟩ := Filter.eventually_atTop.mp hEv
  set R₁ : ℝ := max (max R R_big) 1
  have hR₁_R : R ≤ R₁ := le_trans (le_max_left R R_big) (le_max_left _ 1)
  have hR₁_big : R_big ≤ R₁ := le_trans (le_max_right R R_big) (le_max_left _ 1)
  have hR₁_one : 1 ≤ R₁ := le_max_right _ 1
  set C₀ : ℝ := max C 0
  have hC₀_nonneg : 0 ≤ C₀ := le_max_right C 0
  have hC_le : C ≤ C₀ := le_max_left C 0
  set f : ℝ → ℝ := fun r => -Real.log (u r)
  set y : ℝ → ℝ := fun r => -(deriv u r / u r)
  set z : ℝ → ℝ := fun r => y r + deriv w r
  have hf_deriv : ∀ r ≥ R, HasDerivAt f (y r) r := by
    intro r hr
    exact ((hdiff r hr).1.hasDerivAt.log (hne r hr)).neg
  have hy_deriv : ∀ r ≥ R,
      HasDerivAt y (-deriv (deriv u) r / u r + (y r) ^ 2) r := by
    intro r hr
    exact hasDerivAt_neg_div (hdiff r hr).1 (hdiff r hr).2.1 (hne r hr)
  have hz_deriv : ∀ r ≥ R,
      HasDerivAt z (-deriv (deriv u) r / u r + (y r) ^ 2 + deriv (deriv w) r) r := by
    intro r hr
    exact (hy_deriv r hr).add (hdiff r hr).2.2.2.hasDerivAt
  have hdy_ge : ∀ r ≥ R, y r * z r - C₀ ≤ deriv y r := by
    intro r hr
    rw [(hy_deriv r hr).deriv]
    have h2 := hineq2 r hr
    have hcalc : -deriv (deriv u) r / u r + deriv u r / u r * deriv w r =
        (-deriv (deriv u) r / u r + (y r) ^ 2) - y r * z r := by
      simp only [y, z]
      ring
    linarith
  have hdz_ge : ∀ r ≥ R, (y r) ^ 2 - C₀ ≤ deriv z r := by
    intro r hr
    rw [(hz_deriv r hr).deriv]
    have h1 := hineq1 r hr
    linarith
  have hf_lower : ∀ r ≥ R₁, r * r - Real.log M ≤ f r := by
    intro r hr
    have hr_R : R ≤ r := le_trans hR₁_R hr
    have hr_big : R_big ≤ r := le_trans hR₁_big hr
    have hr_one : 1 ≤ r := le_trans hR₁_one hr
    have hbound := hR_big r hr_big
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] at hbound
    have hu_abs_pos : 0 < |u r| := abs_pos.mpr (hne r hr_R)
    have hlog_le : Real.log |u r| ≤ Real.log (M * Real.exp (-(r ^ (2 + ε)))) :=
      Real.log_le_log hu_abs_pos hbound
    rw [Real.log_abs, Real.log_mul hM.ne' (Real.exp_pos _).ne', Real.log_exp] at hlog_le
    have hrpow : r ^ (2 : ℝ) ≤ r ^ (2 + ε) :=
      Real.rpow_le_rpow_of_exponent_le hr_one (by linarith)
    have hrpow2 : r ^ (2 : ℝ) = r * r := by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq]
    rw [hrpow2] at hrpow
    simp only [f]
    linarith
  -- Step 5: Φ(r) = z(r) - 2 f(r) + (1 + C₀) r is monotone on [R₁, ∞)
  set Φ : ℝ → ℝ := fun r => z r - 2 * f r + (1 + C₀) * r
  have hΦ_deriv : ∀ r ≥ R, HasDerivAt Φ (deriv z r - 2 * y r + (1 + C₀)) r := by
    intro r hr
    have hz' : HasDerivAt z (deriv z r) r := (hz_deriv r hr).differentiableAt.hasDerivAt
    have hf' : HasDerivAt (fun t => 2 * f t) (2 * y r) r := (hf_deriv r hr).const_mul 2
    have hl' : HasDerivAt (fun t => (1 + C₀) * t) (1 + C₀) r := by
      simpa using (hasDerivAt_id r).const_mul (1 + C₀)
    exact (hz'.sub hf').add hl'
  have hΦ_mono : MonotoneOn Φ (Ici R₁) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici R₁)
    · intro r hr
      exact (hΦ_deriv r (le_trans hR₁_R hr)).continuousAt.continuousWithinAt
    · intro r hr
      rw [interior_Ici] at hr
      exact (hΦ_deriv r (le_trans hR₁_R (le_of_lt hr))).differentiableAt.differentiableWithinAt
    · intro r hr
      rw [interior_Ici] at hr
      have hrR : R ≤ r := le_trans hR₁_R (le_of_lt hr)
      rw [(hΦ_deriv r hrR).deriv]
      have hdz := hdz_ge r hrR
      nlinarith [sq_nonneg (y r - 1)]
  set K : ℝ := 2 * C₀ + 2
  have hK_pos : 0 < K := by linarith
  set R₂ : ℝ := max R₁ (1 + C₀ + |Φ R₁| + 2 * |Real.log M| + K + 1)
  have hR₂_R₁ : R₁ ≤ R₂ := le_max_left _ _
  have hR₂_R : R ≤ R₂ := le_trans hR₁_R hR₂_R₁
  have hR₂_big : 1 + C₀ + |Φ R₁| + 2 * |Real.log M| + K + 1 ≤ R₂ := le_max_right _ _
  have hz_ge_K : ∀ r ≥ R₂, K ≤ z r := by
    intro r hr
    have hr1 : R₁ ≤ r := le_trans hR₂_R₁ hr
    have hmono : Φ R₁ ≤ Φ r := hΦ_mono (mem_Ici.mpr le_rfl) hr1 hr1
    have hfl := hf_lower r hr1
    have hr_one : 1 ≤ r := le_trans hR₁_one hr1
    have h1 : -|Φ R₁| ≤ Φ R₁ := neg_abs_le _
    have h2 : Real.log M ≤ |Real.log M| := le_abs_self _
    have h3 : 1 + C₀ + |Φ R₁| + 2 * |Real.log M| + K + 1 ≤ r := le_trans hR₂_big hr
    have h4 : z R₁ - 2 * f R₁ + (1 + C₀) * R₁ = Φ R₁ := rfl
    have h5 : z r - 2 * f r + (1 + C₀) * r = Φ r := rfl
    have hsq : r * (1 + C₀ + |Φ R₁| + 2 * |Real.log M| + K + 1) ≤ r * r :=
      mul_le_mul_of_nonneg_left h3 (by linarith)
    nlinarith [abs_nonneg (Φ R₁), abs_nonneg (Real.log M)]
  -- Step 6: There exists r₀ ≥ R₂ with K ≤ y r₀
  have hexists_r₀ : ∃ r₀ ≥ R₂, K ≤ y r₀ := by
    by_contra hno
    push Not at hno
    set g : ℝ → ℝ := fun r => f r - K * r
    have hg_deriv : ∀ r ≥ R, HasDerivAt g (y r - K) r := by
      intro r hr
      have hl : HasDerivAt (fun t => K * t) K r := by
        simpa using (hasDerivAt_id r).const_mul K
      exact (hf_deriv r hr).sub hl
    have hg_anti : AntitoneOn g (Ici R₂) := by
      apply antitoneOn_of_deriv_nonpos (convex_Ici R₂)
      · intro r hr
        exact (hg_deriv r (le_trans hR₂_R hr)).continuousAt.continuousWithinAt
      · intro r hr
        rw [interior_Ici] at hr
        exact (hg_deriv r (le_trans hR₂_R (le_of_lt hr))).differentiableAt.differentiableWithinAt
      · intro r hr
        rw [interior_Ici] at hr
        rw [(hg_deriv r (le_trans hR₂_R (le_of_lt hr))).deriv]
        linarith [hno r (le_of_lt hr)]
    set r_test : ℝ := max R₂ (K + |g R₂| + |Real.log M| + 1)
    have hrt_R₂ : R₂ ≤ r_test := le_max_left _ _
    have hrt_big : K + |g R₂| + |Real.log M| + 1 ≤ r_test := le_max_right _ _
    have hrt_R₁ : R₁ ≤ r_test := le_trans hR₂_R₁ hrt_R₂
    have hrt_one : 1 ≤ r_test := le_trans hR₁_one hrt_R₁
    have hgle : g r_test ≤ g R₂ := hg_anti (mem_Ici.mpr le_rfl) hrt_R₂ hrt_R₂
    have hfl := hf_lower r_test hrt_R₁
    have h1 : g R₂ ≤ |g R₂| := le_abs_self _
    have h2 : Real.log M ≤ |Real.log M| := le_abs_self _
    have h3 : f r_test - K * r_test = g r_test := rfl
    have hsq : r_test * (K + |g R₂| + |Real.log M| + 1) ≤ r_test * r_test :=
      mul_le_mul_of_nonneg_left hrt_big (by linarith)
    nlinarith [abs_nonneg (g R₂), abs_nonneg (Real.log M)]
  obtain ⟨r₀, hr₀_R₂, hy_r₀⟩ := hexists_r₀
  -- Step 7: y r ≥ K for all r ≥ r₀
  have hy_ge_K : ∀ r ≥ r₀, K ≤ y r := by
    intro r₂ hr₂
    by_contra hlt
    push Not at hlt
    set S : Set ℝ := Icc r₀ r₂ ∩ y ⁻¹' Ici K
    have hy_cont : ContinuousOn y (Icc r₀ r₂) := by
      intro t ht
      exact (hy_deriv t (le_trans hR₂_R (le_trans hr₀_R₂ ht.1))).continuousAt.continuousWithinAt
    have hS_closed : IsClosed S :=
      hy_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
    have hS_compact : IsCompact S :=
      IsCompact.of_isClosed_subset isCompact_Icc hS_closed inter_subset_left
    have hr₀_mem : r₀ ∈ S := ⟨⟨le_rfl, hr₂⟩, hy_r₀⟩
    obtain ⟨t₀, ht₀_mem, ht₀_max⟩ := hS_compact.exists_isMaxOn ⟨r₀, hr₀_mem⟩ continuousOn_id
    have ht₀_lt : t₀ < r₂ := by
      rcases lt_or_eq_of_le ht₀_mem.1.2 with h | rfl
      · exact h
      · exact absurd ht₀_mem.2 (not_le.mpr hlt)
    have ht₀_R₂ : R₂ ≤ t₀ := le_trans hr₀_R₂ ht₀_mem.1.1
    have ht₀_R : R ≤ t₀ := le_trans hR₂_R ht₀_R₂
    have hdy_pos : 0 < deriv y t₀ := by
      have h1 := hdy_ge t₀ ht₀_R
      have h2 := hz_ge_K t₀ ht₀_R₂
      have h3 : K ≤ y t₀ := ht₀_mem.2
      nlinarith
    have hslope : Tendsto (slope y t₀) (𝓝[>] t₀) (𝓝 (deriv y t₀)) :=
      (hasDerivAt_iff_tendsto_slope_left_right.mp (hy_deriv t₀ ht₀_R).differentiableAt.hasDerivAt).2
    have hev1 : ∀ᶠ t in 𝓝[>] t₀, 0 < slope y t₀ t :=
      hslope.eventually (Ioi_mem_nhds hdy_pos)
    have hev2 : ∀ᶠ t in 𝓝[>] t₀, t < r₂ :=
      nhdsWithin_le_nhds (Iio_mem_nhds ht₀_lt)
    have hev3 : ∀ᶠ t in 𝓝[>] t₀, t₀ < t := self_mem_nhdsWithin
    obtain ⟨t, ht_slope, ht_lt, ht_gt⟩ := (hev1.and (hev2.and hev3)).exists
    rw [slope_def_field] at ht_slope
    have hsub_pos : 0 < t - t₀ := sub_pos.mpr ht_gt
    have hyt_gt : y t₀ < y t := by
      have := (div_pos_iff_of_pos_right hsub_pos).mp ht_slope
      linarith
    have ht_mem : t ∈ S := ⟨⟨le_trans ht₀_mem.1.1 (le_of_lt ht_gt), le_of_lt ht_lt⟩,
      le_trans ht₀_mem.2 (le_of_lt hyt_gt)⟩
    have ht_le : t ≤ t₀ := ht₀_max ht_mem
    linarith
  -- Step 8 & 9: Blowup of q(r) = (y r)⁻¹ + (z r)⁻¹
  set q : ℝ → ℝ := fun r => (y r)⁻¹ + (z r)⁻¹
  have hq_deriv : ∀ r ≥ r₀,
      HasDerivAt q (-deriv y r / (y r) ^ 2 + -deriv z r / (z r) ^ 2) r := by
    intro r hr
    have hrR : R ≤ r := le_trans hR₂_R (le_trans hr₀_R₂ hr)
    have hy_pos : 0 < y r := lt_of_lt_of_le hK_pos (hy_ge_K r hr)
    have hz_pos : 0 < z r := lt_of_lt_of_le hK_pos (hz_ge_K r (le_trans hr₀_R₂ hr))
    have hy' : HasDerivAt y (deriv y r) r := (hy_deriv r hrR).differentiableAt.hasDerivAt
    have hz' : HasDerivAt z (deriv z r) r := (hz_deriv r hrR).differentiableAt.hasDerivAt
    exact (hy'.inv hy_pos.ne').add (hz'.inv hz_pos.ne')
  set ψ : ℝ → ℝ := fun r => q r + r / 2
  have hψ_deriv : ∀ r ≥ r₀,
      HasDerivAt ψ (-deriv y r / (y r) ^ 2 + -deriv z r / (z r) ^ 2 + 1 / 2) r := by
    intro r hr
    have hl : HasDerivAt (fun t : ℝ => t / 2) (1 / 2) r := by
      simpa using (hasDerivAt_id r).div_const 2
    exact (hq_deriv r hr).add hl
  have hψ_anti : AntitoneOn ψ (Ici r₀) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici r₀)
    · intro r hr
      exact (hψ_deriv r hr).continuousAt.continuousWithinAt
    · intro r hr
      rw [interior_Ici] at hr
      exact (hψ_deriv r (le_of_lt hr)).differentiableAt.differentiableWithinAt
    · intro r hr
      rw [interior_Ici] at hr
      have hrr₀ : r₀ ≤ r := le_of_lt hr
      have hrR₂ : R₂ ≤ r := le_trans hr₀_R₂ hrr₀
      have hrR : R ≤ r := le_trans hR₂_R hrR₂
      rw [(hψ_deriv r hrr₀).deriv]
      have hyK : K ≤ y r := hy_ge_K r hrr₀
      have hzK : K ≤ z r := hz_ge_K r hrR₂
      have hy_pos : 0 < y r := lt_of_lt_of_le hK_pos hyK
      have hz_pos : 0 < z r := lt_of_lt_of_le hK_pos hzK
      have hdy : y r * z r / 2 ≤ deriv y r := by
        have := hdy_ge r hrR
        nlinarith
      have hdz : (y r) ^ 2 / 2 ≤ deriv z r := by
        have := hdz_ge r hrR
        nlinarith
      have hle := inv_sum_deriv_le hy_pos hz_pos hdy hdz
      linarith
  have hqr₀_pos : 0 < q r₀ := by
    have hy_pos : 0 < y r₀ := lt_of_lt_of_le hK_pos hy_r₀
    have hz_pos : 0 < z r₀ := lt_of_lt_of_le hK_pos (hz_ge_K r₀ hr₀_R₂)
    positivity
  set r_end : ℝ := r₀ + 2 * q r₀ + 1
  have hr_end_ge : r₀ ≤ r_end := by linarith
  have hψ_le : ψ r_end ≤ ψ r₀ := hψ_anti (mem_Ici.mpr le_rfl) hr_end_ge hr_end_ge
  have hqr_end_pos : 0 < q r_end := by
    have hy_pos : 0 < y r_end := lt_of_lt_of_le hK_pos (hy_ge_K r_end hr_end_ge)
    have hz_pos : 0 < z r_end := lt_of_lt_of_le hK_pos (hz_ge_K r_end (le_trans hr₀_R₂ hr_end_ge))
    positivity
  simp only [ψ, r_end] at hψ_le
  linarith
