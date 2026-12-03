import OMAStatements.S_arxiv_2309_09961
import Mathlib

namespace OMA.S_arxiv_2309_09961

private def e1 (t : ℝ) : E 1 := WithLp.toLp 2 (fun _ : Fin 1 => t)

private lemma e1_apply (t : ℝ) : (e1 t).ofLp 0 = t := rfl

private lemma e1_sub (s t : ℝ) : e1 s - e1 t = e1 (s - t) := by
  ext i; fin_cases i; rfl

private lemma e1_smul (c t : ℝ) : c • e1 t = e1 (c * t) := by
  ext i; fin_cases i; rfl

private lemma norm_e1 (t : ℝ) : ‖e1 t‖ = |t| := by
  rw [EuclideanSpace.norm_eq]
  simp [e1, Real.sqrt_sq_eq_abs]

private lemma norm_E1 (x : E 1) : ‖x‖ = |x.ofLp 0| := by
  have hx : x = e1 (x.ofLp 0) := by ext i; fin_cases i; rfl
  conv_lhs => rw [hx]
  exact norm_e1 _

private noncomputable def proj0 : E 1 →L[ℝ] ℝ :=
  (EuclideanSpace.proj (0 : Fin 1)).toContinuousLinearMap

private lemma proj0_apply (x : E 1) : proj0 x = x.ofLp 0 := rfl

private lemma lift1D_grad {g g' : ℝ → ℝ} (hderiv : ∀ t : ℝ, HasDerivAt g (g' t) t)
    (x : E 1) : gradient (fun y : E 1 => g (y.ofLp 0)) x = e1 (g' (x.ofLp 0)) := by
  have hproj : HasFDerivAt (fun y : E 1 => y.ofLp 0) proj0 x := proj0.hasFDerivAt
  have hcomp : HasFDerivAt (fun y : E 1 => g (y.ofLp 0))
      ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (g' (x.ofLp 0))).comp proj0) x :=
    (hderiv (x.ofLp 0)).hasFDerivAt.comp x hproj
  have heq : ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (g' (x.ofLp 0))).comp proj0) =
      InnerProductSpace.toDual ℝ (E 1) (e1 (g' (x.ofLp 0))) := by
    ext y
    simp [e1, proj0_apply, InnerProductSpace.toDual_apply_apply,
      EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
  rw [heq] at hcomp
  exact (hasGradientAt_iff_hasFDerivAt.2 hcomp).gradient

private lemma lift1D_smoothConvex {g g' : ℝ → ℝ}
    (hderiv : ∀ t : ℝ, HasDerivAt g (g' t) t)
    (hmono : Monotone g')
    (hlip : ∀ s t : ℝ, |g' s - g' t| ≤ |s - t|) :
    IsSmoothConvex 1 (fun y : E 1 => g (y.ofLp 0)) := by
  have hdiffR : Differentiable ℝ g := fun t => (hderiv t).differentiableAt
  have hderiv_eq : deriv g = g' := funext fun t => (hderiv t).deriv
  have hconvR : ConvexOn ℝ Set.univ g := by
    apply Monotone.convexOn_univ_of_deriv hdiffR
    rw [hderiv_eq]
    exact hmono
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨convex_univ, ?_⟩
    intro x _ y _ a b ha hb hab
    have h1 := hconvR.2 (Set.mem_univ (x.ofLp 0)) (Set.mem_univ (y.ofLp 0)) ha hb hab
    simpa [smul_eq_mul] using h1
  · intro x
    have hproj : DifferentiableAt ℝ (fun y : E 1 => y.ofLp 0) x := proj0.differentiableAt
    exact (hderiv (x.ofLp 0)).differentiableAt.comp x hproj
  · intro x y
    rw [lift1D_grad hderiv x, lift1D_grad hderiv y, e1_sub, norm_e1, norm_E1, one_mul]
    exact hlip (x.ofLp 0) (y.ofLp 0)

private noncomputable def quadG (t : ℝ) : ℝ := t ^ 2 / 2

private lemma hasDerivAt_quadG (t : ℝ) : HasDerivAt quadG t t := by
  have h1 : HasDerivAt (fun x : ℝ => x ^ 2) (2 * t) t := by
    simpa using hasDerivAt_pow 2 t
  have h2 := h1.div_const (2 : ℝ)
  refine h2.congr_deriv ?_
  ring

private lemma isSmoothConvex_quad : IsSmoothConvex 1 (fun y : E 1 => quadG (y.ofLp 0)) :=
  lift1D_smoothConvex hasDerivAt_quadG monotone_id (fun _ _ => le_rfl)

private lemma quad_bound_of_straightforward {t : ℕ} (h : Fin t → ℝ)
    (hsf : Straightforward h) (hsum_pos : 0 < ∑ i, h i) :
    (∏ i : Fin t, (1 - h i)) ^ 2 < 1 := by
  rcases hsf with ⟨Δ, hΔ, hsw⟩
  let δ : ℝ := min Δ (1 / 2) / 2
  have hδ_pos : 0 < δ := by positivity
  have hδ_le_Δ : δ ≤ 1 * (1 : ℝ) ^ 2 * Δ := by
    have : min Δ (1 / 2) ≤ Δ := min_le_left _ _
    dsimp only [δ]; linarith
  have hδ_le_half : δ ≤ 1 / 2 := by
    have : min Δ (1 / 2) ≤ 1 / 2 := min_le_right _ _
    dsimp only [δ]; linarith
  let f : E 1 → ℝ := fun y => quadG (y.ofLp 0)
  let x0 : E 1 := e1 (Real.sqrt (2 * δ))
  have hx0_norm : ‖x0 - 0‖ ≤ 1 := by
    rw [sub_zero, norm_e1, abs_of_nonneg (Real.sqrt_nonneg _)]
    have hle : 2 * δ ≤ 1 := by linarith
    calc Real.sqrt (2 * δ) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt hle
      _ = 1 := Real.sqrt_one
  have hfx0 : f x0 - f 0 ≤ δ := by
    simp only [f, quadG, x0, e1_apply]
    change (Real.sqrt (2 * δ)) ^ 2 / 2 - (0 : ℝ) ^ 2 / 2 ≤ δ
    rw [Real.sq_sqrt (by linarith)]
    linarith
  have hgrad0 : gradient f 0 = 0 := by
    rw [lift1D_grad hasDerivAt_quadG]
    ext i; fin_cases i; rfl
  have hbound := hsw 1 1 zero_lt_one zero_lt_one δ ⟨hδ_pos.le, hδ_le_Δ⟩ 1 f x0 0
    isSmoothConvex_quad hx0_norm hfx0 hgrad0
  have hiter : ∀ k ≤ t, gdIter f 1 h x0 k =
      e1 ((∏ i ∈ Finset.univ.filter (fun i : Fin t => i.val < k), (1 - h i)) * Real.sqrt (2 * δ)) := by
    intro k
    induction k with
    | zero =>
      intro _
      simp [gdIter, x0]
    | succ k ih =>
      intro hk
      have hkt : k < t := hk
      rw [gdIter, dif_pos hkt, ih (Nat.le_of_lt hkt)]
      rw [lift1D_grad hasDerivAt_quadG, e1_apply, div_one, e1_smul, e1_sub]
      congr 1
      have hfilt : Finset.univ.filter (fun i : Fin t => i.val < k + 1) =
          insert ⟨k, hkt⟩ (Finset.univ.filter (fun i : Fin t => i.val < k)) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
        omega
      have hnm : (⟨k, hkt⟩ : Fin t) ∉ Finset.univ.filter (fun i : Fin t => i.val < k) := by simp
      rw [hfilt, Finset.prod_insert hnm]
      ring
  have hiter_t : gdIter f 1 h x0 t = e1 ((∏ i : Fin t, (1 - h i)) * Real.sqrt (2 * δ)) := by
    have h1 := hiter t le_rfl
    have hall : Finset.univ.filter (fun i : Fin t => i.val < t) = Finset.univ := by
      ext i; simp
    rw [hall] at h1
    exact h1
  rw [hiter_t] at hbound
  have hval : f (e1 ((∏ i : Fin t, (1 - h i)) * Real.sqrt (2 * δ))) - f 0 =
      (∏ i : Fin t, (1 - h i)) ^ 2 * δ := by
    simp only [f, quadG, e1_apply]
    change ((∏ i : Fin t, (1 - h i)) * Real.sqrt (2 * δ)) ^ 2 / 2 - (0 : ℝ) ^ 2 / 2 = _
    rw [mul_pow, Real.sq_sqrt (by linarith)]
    ring
  rw [hval] at hbound
  have hstrict : δ - (∑ i, h i) / (1 * (1 : ℝ) ^ 2) * δ ^ 2 < δ := by
    have : 0 < (∑ i, h i) / (1 * (1 : ℝ) ^ 2) * δ ^ 2 := by positivity
    linarith
  have hlt : (∏ i : Fin t, (1 - h i)) ^ 2 * δ < 1 * δ := by linarith
  exact lt_of_mul_lt_mul_right hlt hδ_pos.le

private noncomputable def huberG (c t : ℝ) : ℝ :=
  if t ≤ -c then -c * t - c ^ 2 / 2
  else if t ≤ c then t ^ 2 / 2
  else c * t - c ^ 2 / 2

private noncomputable def huberG' (c t : ℝ) : ℝ := max (-c) (min c t)

private lemma hasDerivAt_huberG {c : ℝ} (hc : 0 < c) (t : ℝ) :
    HasDerivAt (huberG c) (huberG' c t) t := by
  have h1 : ∀ x, x < -c → HasDerivAt (huberG c) (-c) x := by
    intro x hx
    have hev : huberG c =ᶠ[nhds x] fun y => -c * y - c ^ 2 / 2 := by
      filter_upwards [Iio_mem_nhds hx] with y (hy : y < -c)
      simp [huberG, le_of_lt hy]
    have hd : HasDerivAt (fun y : ℝ => -c * y - c ^ 2 / 2) (-c) x := by
      simpa using ((hasDerivAt_id x).const_mul (-c)).sub_const (c ^ 2 / 2)
    exact hd.congr_of_eventuallyEq hev
  have h2 : ∀ x, -c < x → x < c → HasDerivAt (huberG c) x x := by
    intro x hx1 hx2
    have hev : huberG c =ᶠ[nhds x] fun y => y ^ 2 / 2 := by
      filter_upwards [Ioo_mem_nhds hx1 hx2] with y (hy : -c < y ∧ y < c)
      simp [huberG, not_le.2 hy.1, le_of_lt hy.2]
    exact (hasDerivAt_quadG x).congr_of_eventuallyEq hev
  have h3 : ∀ x, c < x → HasDerivAt (huberG c) c x := by
    intro x hx
    have hev : huberG c =ᶠ[nhds x] fun y => c * y - c ^ 2 / 2 := by
      filter_upwards [Ioi_mem_nhds hx] with y (hy : c < y)
      have hneg_lt : -c < y := by linarith
      simp [huberG, not_le.2 hneg_lt, not_le.2 hy]
    have hd : HasDerivAt (fun y : ℝ => c * y - c ^ 2 / 2) c x := by
      simpa using ((hasDerivAt_id x).const_mul c).sub_const (c ^ 2 / 2)
    exact hd.congr_of_eventuallyEq hev
  by_cases hlt1 : t < -c
  · have : huberG' c t = -c := by
      dsimp only [huberG']
      rw [min_eq_right (by linarith), max_eq_left (by linarith)]
    rw [this]; exact h1 t hlt1
  · by_cases heq1 : t = -c
    · rw [heq1]
      have hg' : huberG' c (-c) = -c := by
        dsimp only [huberG']
        rw [min_eq_right (by linarith), max_self]
      rw [hg', hasDerivAt_iff_tendsto_slope]
      have hleft : Filter.Tendsto (slope (huberG c) (-c)) (nhdsWithin (-c) (Set.Iio (-c))) (nhds (-c)) := by
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with y (hy : y < -c)
        simp only [slope_def_field, huberG, le_rfl, ↓reduceIte, le_of_lt hy]
        have hne : y - -c ≠ 0 := sub_ne_zero.2 hy.ne
        field_simp [hne]; ring
      have hright : Filter.Tendsto (slope (huberG c) (-c)) (nhdsWithin (-c) (Set.Ioi (-c))) (nhds (-c)) := by
        have htend : Filter.Tendsto (fun y : ℝ => (y - c) / 2) (nhdsWithin (-c) (Set.Ioi (-c))) (nhds (-c)) := by
          have hcont : Continuous (fun y : ℝ => (y - c) / 2) :=
            (continuous_id.sub continuous_const).div_const 2
          have := hcont.tendsto (-c) |>.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (-c)))
          simpa [show (-c - c) / 2 = -c by ring] using this
        refine htend.congr' ?_
        have hltc : ∀ᶠ y in nhdsWithin (-c) (Set.Ioi (-c)), y < c :=
          nhdsWithin_le_nhds (Iio_mem_nhds (by linarith))
        filter_upwards [self_mem_nhdsWithin, hltc] with y (hy1 : -c < y) hy2
        simp only [slope_def_field, huberG, le_rfl, ↓reduceIte, not_le.2 hy1, le_of_lt hy2]
        have hne : y - -c ≠ 0 := sub_ne_zero.2 hy1.ne'
        field_simp [hne]; ring
      have hunion : nhdsWithin (-c) ({-c}ᶜ) =
          nhdsWithin (-c) (Set.Iio (-c)) ⊔ nhdsWithin (-c) (Set.Ioi (-c)) := by
        rw [← nhdsWithin_union, Set.Iio_union_Ioi]
      rw [hunion]
      exact hleft.sup hright
    · by_cases hlt2 : t < c
      · have hgt1 : -c < t := lt_of_le_of_ne (not_lt.1 hlt1) (Ne.symm heq1)
        have : huberG' c t = t := by
          dsimp only [huberG']
          rw [min_eq_right hlt2.le, max_eq_right hgt1.le]
        rw [this]; exact h2 t hgt1 hlt2
      · by_cases heq2 : t = c
        · rw [heq2]
          have hg' : huberG' c c = c := by
            dsimp only [huberG']
            rw [min_self, max_eq_right (by linarith)]
          rw [hg', hasDerivAt_iff_tendsto_slope]
          have hleft : Filter.Tendsto (slope (huberG c) c) (nhdsWithin c (Set.Iio c)) (nhds c) := by
            have htend : Filter.Tendsto (fun y : ℝ => (y + c) / 2) (nhdsWithin c (Set.Iio c)) (nhds c) := by
              have hcont : Continuous (fun y : ℝ => (y + c) / 2) :=
                (continuous_id.add continuous_const).div_const 2
              have := hcont.tendsto c |>.mono_left (nhdsWithin_le_nhds (s := Set.Iio c))
              simpa [show (c + c) / 2 = c by ring] using this
            refine htend.congr' ?_
            have hgtc : ∀ᶠ y in nhdsWithin c (Set.Iio c), -c < y :=
              nhdsWithin_le_nhds (Ioi_mem_nhds (by linarith))
            filter_upwards [self_mem_nhdsWithin, hgtc] with y (hy2 : y < c) hy1
            simp only [slope_def_field, huberG, not_le.2 (show -c < c by linarith), le_rfl,
              ↓reduceIte, not_le.2 hy1, le_of_lt hy2]
            have hne : y - c ≠ 0 := sub_ne_zero.2 hy2.ne
            field_simp [hne]; ring
          have hright : Filter.Tendsto (slope (huberG c) c) (nhdsWithin c (Set.Ioi c)) (nhds c) := by
            refine tendsto_const_nhds.congr' ?_
            filter_upwards [self_mem_nhdsWithin] with y (hy : c < y)
            have hneg_lt : -c < y := by linarith
            simp only [slope_def_field, huberG, not_le.2 (show -c < c by linarith), le_rfl,
              ↓reduceIte, not_le.2 hneg_lt, not_le.2 hy]
            have hne : y - c ≠ 0 := sub_ne_zero.2 hy.ne'
            field_simp [hne]; ring
          have hunion : nhdsWithin c ({c}ᶜ) =
              nhdsWithin c (Set.Iio c) ⊔ nhdsWithin c (Set.Ioi c) := by
            rw [← nhdsWithin_union, Set.Iio_union_Ioi]
          rw [hunion]
          exact hleft.sup hright
        · have hgt2 : c < t := lt_of_le_of_ne (not_lt.1 hlt2) (Ne.symm heq2)
          have : huberG' c t = c := by
            dsimp only [huberG']
            rw [min_eq_left hgt2.le, max_eq_right (by linarith)]
          rw [this]; exact h3 t hgt2

private lemma isSmoothConvex_huber {c : ℝ} (hc : 0 < c) :
    IsSmoothConvex 1 (fun y : E 1 => huberG c (y.ofLp 0)) := by
  have hmono : Monotone (huberG' c) := fun s t hst =>
    max_le_max_left (-c) (min_le_min_left c hst)
  have hstep : ∀ x y : ℝ, x ≤ y → huberG' c y - huberG' c x ≤ y - x := by
    intro x y hxy
    dsimp only [huberG']
    rcases le_total c x with hcx | hxc
    · rw [min_eq_left hcx, min_eq_left (le_trans hcx hxy)]
      linarith
    · rcases le_total (-c) x with hnx | hxn
      · rw [min_eq_right hxc, max_eq_right hnx]
        have : max (-c) (min c y) ≤ y := max_le (by linarith) (min_le_right c y)
        linarith
      · rw [min_eq_right hxc, max_eq_left hxn]
        have : max (-c) (min c y) ≤ -c + (y - x) :=
          max_le (by linarith) (le_trans (min_le_right c y) (by linarith))
        linarith
  refine lift1D_smoothConvex (hasDerivAt_huberG hc) hmono ?_
  intro s t
  rcases le_total s t with hst | hts
  · rw [abs_of_nonpos (sub_nonpos.2 (hmono hst)), abs_of_nonpos (sub_nonpos.2 hst)]
    have := hstep s t hst
    linarith
  · rw [abs_of_nonneg (sub_nonneg.2 (hmono hts)), abs_of_nonneg (sub_nonneg.2 hts)]
    exact hstep t s hts

private lemma huber_step_pos {c t : ℝ} (hc : 0 < c) (ht : c ≤ t) : huberG' c t = c := by
  dsimp only [huberG']
  rw [min_eq_left ht, max_eq_right (by linarith)]

private lemma huber_step_neg {c t : ℝ} (hc : 0 < c) (ht : t ≤ -c) : huberG' c t = -c := by
  dsimp only [huberG']
  rw [min_eq_right (by linarith), max_eq_left ht]

private lemma huber_val_ge {c t : ℝ} (hc : 0 < c) (ht : c ≤ t) :
    huberG c t = c * t - c ^ 2 / 2 := by
  unfold huberG
  rw [if_neg (by linarith)]
  split_ifs with h
  · have heq : t = c := le_antisymm h ht
    rw [heq]; ring
  · rfl

private lemma huber_val_le {c t : ℝ} (ht : t ≤ -c) :
    huberG c t = -c * t - c ^ 2 / 2 := by
  unfold huberG
  rw [if_pos ht]

private lemma huber_contra {a b : ℝ} (hsf : Straightforward ![a, b, a])
    (hsum : 0 < 2 * a + b) (k0 : ℝ) (hk0 : 1 ≤ k0)
    (hpath : ∃ k3 : ℝ, |k3| ≥ k0 ∧
      ∀ c : ℝ, 0 < c →
        let f : E 1 → ℝ := fun y => huberG c (y.ofLp 0)
        gdIter f 1 ![a, b, a] (e1 (k0 * c)) 3 = e1 (k3 * c)) : False := by
  rcases hsf with ⟨Δ, hΔ, hsw⟩
  rcases hpath with ⟨k3, hk3, hiter3⟩
  let c : ℝ := min (1 / k0) (Δ / k0) / 2
  have hk0_pos : 0 < k0 := by linarith
  have hmin_pos : 0 < min (1 / k0) (Δ / k0) := by positivity
  have hc_pos : 0 < c := by positivity
  have hc1 : c ≤ Δ / k0 := by
    have : min (1 / k0) (Δ / k0) ≤ Δ / k0 := min_le_right _ _
    dsimp only [c]; linarith
  have hc2 : c ≤ 1 / k0 := by
    have : min (1 / k0) (Δ / k0) ≤ 1 / k0 := min_le_left _ _
    dsimp only [c]; linarith
  have hkc_le_1 : k0 * c ≤ 1 := by
    have := mul_le_mul_of_nonneg_left hc2 hk0_pos.le
    rwa [mul_div_cancel₀ _ hk0_pos.ne'] at this
  have hkc_le_Δ : k0 * c ≤ Δ := by
    have := mul_le_mul_of_nonneg_left hc1 hk0_pos.le
    rwa [mul_div_cancel₀ _ hk0_pos.ne'] at this
  let f : E 1 → ℝ := fun y => huberG c (y.ofLp 0)
  let x0 : E 1 := e1 (k0 * c)
  have hx0_ge : c ≤ k0 * c := by nlinarith
  have hfx0_eq : f x0 - f 0 = c * (k0 * c) - c ^ 2 / 2 := by
    simp only [f, x0, e1_apply]
    have h0 : huberG c 0 = 0 := by unfold huberG; rw [if_neg (by linarith), if_pos hc_pos.le]; ring
    change huberG c (k0 * c) - huberG c 0 = _
    rw [h0, sub_zero, huber_val_ge hc_pos hx0_ge]
  let δ : ℝ := c * (k0 * c) - c ^ 2 / 2
  have hδ_pos : 0 < δ := by
    dsimp only [δ]; nlinarith
  have hδ_le_Δ : δ ≤ 1 * (1 : ℝ) ^ 2 * Δ := by
    have hc_le_1 : c ≤ 1 := by nlinarith
    dsimp only [δ]
    nlinarith
  have hx0_norm : ‖x0 - 0‖ ≤ 1 := by
    rw [sub_zero, norm_e1, abs_of_nonneg (by positivity)]
    exact hkc_le_1
  have hgrad0 : gradient f 0 = 0 := by
    rw [lift1D_grad (hasDerivAt_huberG hc_pos)]
    ext i; fin_cases i
    change huberG' c 0 = 0
    dsimp only [huberG']
    rw [min_eq_right hc_pos.le, max_eq_right (by linarith)]
  have hbound := hsw 1 1 zero_lt_one zero_lt_one δ ⟨hδ_pos.le, hδ_le_Δ⟩ 1 f x0 0
    (isSmoothConvex_huber hc_pos) hx0_norm (by rw [hfx0_eq]) hgrad0
  rw [hiter3 c hc_pos] at hbound
  have hf3_ge : δ ≤ f (e1 (k3 * c)) - f 0 := by
    simp only [f, e1_apply]
    have h0 : huberG c 0 = 0 := by unfold huberG; rw [if_neg (by linarith), if_pos hc_pos.le]; ring
    change δ ≤ huberG c (k3 * c) - huberG c 0
    rw [h0, sub_zero]
    rcases le_or_gt 0 k3 with hk3_nn | hk3_neg
    · have hk3_ge : k0 ≤ k3 := by rwa [abs_of_nonneg hk3_nn] at hk3
      rw [huber_val_ge hc_pos (by nlinarith)]
      dsimp only [δ]; nlinarith
    · have hk3_le : k3 ≤ -k0 := by
        rw [abs_of_neg hk3_neg] at hk3; linarith
      rw [huber_val_le (by nlinarith)]
      dsimp only [δ]; nlinarith
  have hsum_eq : ∑ i : Fin 3, (![a, b, a] : Fin 3 → ℝ) i = 2 * a + b := by
    rw [Fin.sum_univ_three]
    simp; ring
  rw [hsum_eq] at hbound
  have hpos_term : 0 < (2 * a + b) / (1 * (1 : ℝ) ^ 2) * δ ^ 2 := by positivity
  linarith

private lemma gdIter3_eq (f : E 1 → ℝ) (a b : ℝ) (x0 : E 1) :
    let x1 := x0 - a • gradient f x0
    let x2 := x1 - b • gradient f x1
    gdIter f 1 ![a, b, a] x0 3 = x2 - a • gradient f x2 := by
  dsimp only [gdIter]
  have ha0 : (![a, b, a] : Fin 3 → ℝ) ⟨0, by decide⟩ = a := rfl
  have hb1 : (![a, b, a] : Fin 3 → ℝ) ⟨1, by decide⟩ = b := rfl
  have ha2 : (![a, b, a] : Fin 3 → ℝ) ⟨2, by decide⟩ = a := rfl
  simp only [Nat.zero_lt_succ, Nat.succ_lt_succ_iff, ↓reduceDIte, ha0, hb1, ha2, div_one]

private theorem main_proof :
    (∀ h : Fin 1 → ℝ, Straightforward h → ∑ i, h i < 2) ∧
    (∀ a b : ℝ, Straightforward ![a, b, a] → 2 * a + b < 8) := by
  constructor
  · intro h hsf
    by_contra hge
    push Not at hge
    have hsum_pos : 0 < ∑ i, h i := by linarith
    have hqb := quad_bound_of_straightforward h hsf hsum_pos
    simp only [Fin.sum_univ_one] at hge
    simp only [Fin.prod_univ_one] at hqb
    nlinarith
  · intro a b hsf
    by_contra hge
    push Not at hge
    have hsum_pos : 0 < 2 * a + b := by linarith
    have hsum3 : ∑ i : Fin 3, (![a, b, a] : Fin 3 → ℝ) i = 2 * a + b := by
      rw [Fin.sum_univ_three]; simp; ring
    have hqb : ((1 - a) ^ 2 * (1 - b)) ^ 2 < 1 := by
      have := quad_bound_of_straightforward ![a, b, a] hsf (by rwa [hsum3])
      simpa [Fin.prod_univ_three, sq, mul_assoc, mul_left_comm, mul_comm] using this
    by_cases hb_neg : b < 0
    · have ha4 : 4 < a := by linarith
      have h1 : 1 < (1 - a) ^ 2 * (1 - b) := by nlinarith
      nlinarith
    · push Not at hb_neg
      by_cases ha_le : a ≤ 0
      · apply huber_contra hsf hsum_pos 1 le_rfl
        refine ⟨1 - b, ?_, fun c hc => ?_⟩
        · rw [abs_of_neg (by linarith)]; linarith
        · dsimp only
          rw [gdIter3_eq]
          simp only [lift1D_grad (hasDerivAt_huberG hc), e1_apply, e1_smul, e1_sub]
          rw [huber_step_pos hc (by linarith)]
          rw [huber_step_pos hc (by nlinarith)]
          rw [huber_step_neg hc (by nlinarith)]
          congr 1; ring
      · push Not at ha_le
        by_cases hbig_b : 2 * a + 2 ≤ b
        · apply huber_contra hsf hsum_pos (a + 1) (by linarith)
          refine ⟨1 - b + a, ?_, fun c hc => ?_⟩
          · rw [abs_of_neg (by linarith)]; linarith
          · dsimp only
            rw [gdIter3_eq]
            simp only [lift1D_grad (hasDerivAt_huberG hc), e1_apply, e1_smul, e1_sub]
            rw [huber_step_pos hc (by nlinarith)]
            rw [huber_step_pos hc (by nlinarith)]
            rw [huber_step_neg hc (by nlinarith)]
            congr 1; ring
        · by_cases hbig_a : b + 2 ≤ a
          · apply huber_contra hsf hsum_pos 1 le_rfl
            refine ⟨1 + b, ?_, fun c hc => ?_⟩
            · rw [abs_of_nonneg (by linarith)]; linarith
            · dsimp only
              rw [gdIter3_eq]
              simp only [lift1D_grad (hasDerivAt_huberG hc), e1_apply, e1_smul, e1_sub]
              rw [huber_step_pos hc (by linarith)]
              rw [huber_step_neg hc (by nlinarith)]
              rw [huber_step_neg hc (by nlinarith)]
              congr 1; ring
          · push Not at hbig_b hbig_a
            have ha_gt : 3 / 2 < a := by linarith
            have hb_gt : 4 / 3 < b := by linarith
            have hprod_ge : 1 ≤ (a - 1) ^ 2 * (b - 1) := by
              by_cases ha3 : 10 / 3 ≤ a
              · nlinarith
              · push Not at ha3
                have hcubic : (a - 1) ^ 2 * (7 - 2 * a) - 1 = (2 * a - 3) * (2 - (a - 2) ^ 2) := by ring
                have hq2 : 0 < 2 - (a - 2) ^ 2 := by nlinarith
                have h1 : 1 < (a - 1) ^ 2 * (7 - 2 * a) := by nlinarith
                have h2 : 7 - 2 * a ≤ b - 1 := by linarith
                have h3 : (a - 1) ^ 2 * (7 - 2 * a) ≤ (a - 1) ^ 2 * (b - 1) :=
                  mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
                linarith
            have heq : (1 - a) ^ 2 * (1 - b) = -((a - 1) ^ 2 * (b - 1)) := by ring
            rw [heq, neg_sq] at hqb
            nlinarith

end OMA.S_arxiv_2309_09961

theorem OMA.solution : type_of% @OMA.S_arxiv_2309_09961.main := OMA.S_arxiv_2309_09961.main_proof
