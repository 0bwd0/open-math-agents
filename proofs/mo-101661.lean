import OMAStatements.S_mo_101661

open OMA.S_mo_101661

private lemma inner_gradient_le_of_uniformConvexOn {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {f : E → ℝ} {μ : ℝ}
    (hf : Differentiable ℝ f) (hconv : UniformConvexOn Set.univ (fun r => μ / 2 * r ^ 2) f)
    (x y : E) :
    inner ℝ (gradient f x) (y - x) ≤ f y - f x - μ / 2 * ‖y - x‖ ^ 2 := by
  have hderiv_line :
      HasDerivAt (fun t : ℝ => f (x + t • (y - x))) (inner ℝ (gradient f x) (y - x)) 0 := by
    have hlin : HasDerivAt (fun t : ℝ => x + t • (y - x)) (y - x) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (y - x)).const_add x
    have hf' : HasFDerivAt f (fderiv ℝ f x) (x + (0 : ℝ) • (y - x)) := by
      rw [zero_smul, add_zero]
      exact (hf x).hasFDerivAt
    have hcomp := hf'.comp_hasDerivAt 0 hlin
    have h_eq : (fderiv ℝ f x) (y - x) = inner ℝ (gradient f x) (y - x) := by
      have hg : gradient f x = (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ f x) := rfl
      rw [hg, InnerProductSpace.toDual_symm_apply]
    rw [← h_eq]
    exact hcomp
  have htend_lhs :
      Filter.Tendsto (fun t : ℝ => (f (x + t • (y - x)) - f x) / t)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (inner ℝ (gradient f x) (y - x))) := by
    simpa [sub_zero, smul_zero, add_zero, div_eq_inv_mul] using
      hderiv_line.tendsto_slope_zero_right
  have htend_rhs :
      Filter.Tendsto (fun t : ℝ => f y - f x - (1 - t) * (μ / 2 * ‖y - x‖ ^ 2))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (f y - f x - μ / 2 * ‖y - x‖ ^ 2)) := by
    have hcont : Continuous (fun t : ℝ => f y - f x - (1 - t) * (μ / 2 * ‖y - x‖ ^ 2)) := by
      continuity
    simpa using (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  have hle :
      ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0),
        (f (x + t • (y - x)) - f x) / t ≤ f y - f x - (1 - t) * (μ / 2 * ‖y - x‖ ^ 2) := by
    have hmem : Set.Ioo (0 : ℝ) 1 ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) :=
      Ioo_mem_nhdsGT one_pos
    filter_upwards [hmem] with t ht
    have ht0 : 0 < t := ht.1
    have ht1 : t < 1 := ht.2
    have hpt : (1 - t) • x + t • y = x + t • (y - x) := by
      rw [sub_smul, one_smul, smul_sub]
      abel
    have huc := hconv.2 (Set.mem_univ x) (Set.mem_univ y)
    specialize @huc (1 - t) t (by linarith) ht0.le (by ring)
    rw [hpt, norm_sub_rev] at huc
    simp only [smul_eq_mul] at huc
    rw [div_le_iff₀ ht0]
    linarith
  exact le_of_tendsto_of_tendsto htend_lhs htend_rhs hle

private lemma inner_gradient_le_of_convexOn {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {g : E → ℝ}
    (hg : Differentiable ℝ g) (hconv : ConvexOn ℝ Set.univ g) (x y : E) :
    inner ℝ (gradient g x) (y - x) ≤ g y - g x := by
  have huc : UniformConvexOn Set.univ (fun r => (0 : ℝ) / 2 * r ^ 2) g := by
    refine ⟨hconv.1, fun x hx y hy a b ha hb hab => ?_⟩
    simpa using hconv.2 hx hy ha hb hab
  simpa using inner_gradient_le_of_uniformConvexOn hg huc x y

theorem OMA.solution : type_of% @OMA.S_mo_101661.main := by
  intro n f g μ x xs hμ hf hg hf_conv hg_conv hg_min hf_min hx_deriv
  have hf_grad :
      ∀ a b, inner ℝ (gradient f a) (b - a) ≤ f b - f a - μ / 2 * ‖b - a‖ ^ 2 :=
    inner_gradient_le_of_uniformConvexOn hf hf_conv
  have hg_grad :
      ∀ a b, inner ℝ (gradient g a) (b - a) ≤ g b - g a :=
    inner_gradient_le_of_convexOn hg hg_conv
  have hf_lb : ∀ y, f xs - ‖gradient f xs‖ ^ 2 / (2 * μ) ≤ f y := by
    intro y
    have h1 := hf_grad xs y
    have hcs : -‖gradient f xs‖ * ‖y - xs‖ ≤ inner ℝ (gradient f xs) (y - xs) := by
      have h := abs_real_inner_le_norm (gradient f xs) (y - xs)
      linarith [neg_abs_le (inner ℝ (gradient f xs) (y - xs))]
    have hsq : 0 ≤ μ / 2 * (‖y - xs‖ - ‖gradient f xs‖ / μ) ^ 2 :=
      mul_nonneg (by positivity) (sq_nonneg _)
    have halg :
        μ / 2 * ‖y - xs‖ ^ 2 - ‖gradient f xs‖ * ‖y - xs‖ + ‖gradient f xs‖ ^ 2 / (2 * μ) =
          μ / 2 * (‖y - xs‖ - ‖gradient f xs‖ / μ) ^ 2 := by
      field_simp
      ring
    linarith
  let M : ℝ := ‖gradient f xs‖ ^ 2 / (2 * μ)
  let R : ℝ := 2 * ‖gradient f xs‖ / μ
  have hball : ∀ y, f y ≤ f xs → y ∈ Metric.closedBall xs R := by
    intro y hy
    rw [Metric.mem_closedBall, dist_eq_norm]
    have h1 := hf_grad xs y
    have hcs : -‖gradient f xs‖ * ‖y - xs‖ ≤ inner ℝ (gradient f xs) (y - xs) := by
      have h := abs_real_inner_le_norm (gradient f xs) (y - xs)
      linarith [neg_abs_le (inner ℝ (gradient f xs) (y - xs))]
    have hquad : μ / 2 * ‖y - xs‖ ^ 2 ≤ ‖gradient f xs‖ * ‖y - xs‖ := by linarith
    by_cases h0 : ‖y - xs‖ = 0
    · rw [h0]
      positivity
    · have hpos : 0 < ‖y - xs‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
      have h2 : μ / 2 * ‖y - xs‖ ≤ ‖gradient f xs‖ := by nlinarith
      rw [le_div_iff₀ hμ]
      linarith
  have h_unif_bound :
      ∀ ε > 0, ∃ T : ℝ, 1 ≤ T ∧
        ∀ t ≥ T, ∀ y, g xs - g y + (f xs - f y) / t ≤ ε / t := by
    intro ε hε
    let K : Set (EuclideanSpace ℝ (Fin n)) := {y | f y ≤ f xs - ε}
    by_cases hK : K.Nonempty
    · have hK_compact : IsCompact K := by
        refine (isCompact_closedBall xs R).of_isClosed_subset
          (isClosed_le hf.continuous continuous_const) ?_
        intro y hy
        exact hball y (by linarith [show f y ≤ f xs - ε from hy])
      obtain ⟨y₀, hy₀_mem, hy₀_min⟩ := hK_compact.exists_isMinOn hK hg.continuous.continuousOn
      have hm_pos : 0 < g y₀ - g xs := by
        by_contra hm
        push Not at hm
        have hy₀_min_g : ∀ w, g y₀ ≤ g w := fun w => le_trans (by linarith [hg_min w]) (hg_min w)
        have hf_xs_le := hf_min y₀ hy₀_min_g
        have hy₀_f : f y₀ ≤ f xs - ε := hy₀_mem
        linarith
      refine ⟨max 1 (M / (g y₀ - g xs)), le_max_left _ _, fun t ht y => ?_⟩
      have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one (le_trans (le_max_left _ _) ht)
      rw [le_div_iff₀ ht_pos]
      have hdiv : g xs - g y + (f xs - f y) / t =
          (t * (g xs - g y) + (f xs - f y)) / t := by
        field_simp
      rw [hdiv, div_mul_cancel₀ _ ht_pos.ne']
      by_cases hy : f y ≤ f xs - ε
      · have hgy : g y₀ ≤ g y := hy₀_min hy
        have htm : M ≤ t * (g y₀ - g xs) := by
          rw [← div_le_iff₀ hm_pos]
          exact le_trans (le_max_right _ _) ht
        have hf_y_lb : f xs - M ≤ f y := hf_lb y
        nlinarith
      · have hgy : g xs ≤ g y := hg_min y
        nlinarith
    · refine ⟨1, le_rfl, fun t ht y => ?_⟩
      have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht
      have hy : f xs - ε < f y := by
        by_contra hle
        push Not at hle
        exact hK ⟨y, hle⟩
      have hgy : g xs ≤ g y := hg_min y
      have : (f xs - f y) / t ≤ ε / t := div_le_div_of_nonneg_right (by linarith) ht_pos.le
      linarith
  let u : ℝ → ℝ := fun t => (1 / 2 : ℝ) * ‖x t - xs‖ ^ 2
  have hu_deriv :
      ∀ t > 0, HasDerivAt u (inner ℝ (x t - xs) (-((1 / t) • gradient f (x t)) - gradient g (x t))) t := by
    intro t ht
    have hxt : HasDerivAt (fun s => x s - xs) (-((1 / t) • gradient f (x t)) - gradient g (x t)) t := by
      simpa using (hx_deriv t ht).sub_const xs
    have hin :
        HasDerivAt (fun s => inner ℝ (x s - xs) (x s - xs))
          (inner ℝ (x t - xs) (-((1 / t) • gradient f (x t)) - gradient g (x t)) +
            inner ℝ (-((1 / t) • gradient f (x t)) - gradient g (x t)) (x t - xs)) t :=
      hxt.inner ℝ hxt
    have h_eq : u = (fun s => (1 / 2 : ℝ) * inner ℝ (x s - xs) (x s - xs)) := by
      ext s
      simp [u]
    rw [h_eq]
    have hmul := hin.const_mul (1 / 2 : ℝ)
    have h_deriv_eq :
        (1 / 2 : ℝ) * (inner ℝ (x t - xs) (-((1 / t) • gradient f (x t)) - gradient g (x t)) +
          inner ℝ (-((1 / t) • gradient f (x t)) - gradient g (x t)) (x t - xs)) =
          inner ℝ (x t - xs) (-((1 / t) • gradient f (x t)) - gradient g (x t)) := by
      rw [real_inner_comm (-((1 / t) • gradient f (x t)) - gradient g (x t)) (x t - xs)]
      ring
    exact h_deriv_eq ▸ hmul
  have hu_ineq :
      ∀ t > 0, deriv u t + μ / t * u t ≤ g xs - g (x t) + (f xs - f (x t)) / t := by
    intro t ht
    rw [(hu_deriv t ht).deriv]
    have h1 := hf_grad (x t) xs
    have h2 := hg_grad (x t) xs
    have hf_comm : inner ℝ (x t - xs) (gradient f (x t)) = -inner ℝ (gradient f (x t)) (xs - x t) := by
      rw [← neg_sub xs (x t), inner_neg_left, real_inner_comm]
    have hg_comm : inner ℝ (x t - xs) (gradient g (x t)) = -inner ℝ (gradient g (x t)) (xs - x t) := by
      rw [← neg_sub xs (x t), inner_neg_left, real_inner_comm]
    have h_inner :
        inner ℝ (x t - xs) (-((1 / t) • gradient f (x t)) - gradient g (x t)) =
          (1 / t) * inner ℝ (gradient f (x t)) (xs - x t) + inner ℝ (gradient g (x t)) (xs - x t) := by
      rw [inner_sub_right, inner_neg_right, inner_smul_right, hf_comm, hg_comm]
      ring
    rw [h_inner]
    have h_div : (1 / t) * inner ℝ (gradient f (x t)) (xs - x t) ≤
        (1 / t) * (f xs - f (x t) - μ / 2 * ‖xs - x t‖ ^ 2) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    rw [norm_sub_rev] at h_div
    have hu_eq : u t = (1 / 2 : ℝ) * ‖x t - xs‖ ^ 2 := rfl
    linarith [show (1 / t) * (μ / 2 * ‖x t - xs‖ ^ 2) = μ / t * u t by rw [hu_eq]; ring,
      show (1 / t) * (f xs - f (x t)) = (f xs - f (x t)) / t by ring]
  rw [Metric.tendsto_atTop]
  intro δ hδ
  let ε : ℝ := μ * δ ^ 2 / 4
  have hε : 0 < ε := by positivity
  obtain ⟨T, hT1, hT_bound⟩ := h_unif_bound ε hε
  have hT_pos : 0 < T := lt_of_lt_of_le zero_lt_one hT1
  let w : ℝ → ℝ := fun t => t ^ μ * u t - (ε / μ) * t ^ μ
  have hw_deriv : ∀ t ≥ T, HasDerivAt w (t ^ (μ - 1) * (t * deriv u t + μ * u t - ε)) t := by
    intro t ht
    have ht_pos : 0 < t := lt_of_lt_of_le hT_pos ht
    have hrpow : HasDerivAt (fun s => s ^ μ) (μ * t ^ (μ - 1)) t :=
      Real.hasDerivAt_rpow_const (Or.inl ht_pos.ne')
    have hu_d : HasDerivAt u (deriv u t) t := by
      rw [(hu_deriv t ht_pos).deriv]
      exact hu_deriv t ht_pos
    have hw1 := hrpow.mul hu_d
    have hw2 := hrpow.const_mul (ε / μ)
    have hpow : t * t ^ (μ - 1) = t ^ μ := by
      rw [← Real.rpow_one_add' ht_pos.le (by linarith)]
      ring_nf
    have h_eq :
        μ * t ^ (μ - 1) * u t + t ^ μ * deriv u t - ε / μ * (μ * t ^ (μ - 1)) =
          t ^ (μ - 1) * (t * deriv u t + μ * u t - ε) := by
      calc μ * t ^ (μ - 1) * u t + t ^ μ * deriv u t - ε / μ * (μ * t ^ (μ - 1))
          = μ * t ^ (μ - 1) * u t + t * t ^ (μ - 1) * deriv u t - ε * t ^ (μ - 1) := by
            rw [hpow]; field_simp
        _ = t ^ (μ - 1) * (t * deriv u t + μ * u t - ε) := by ring
    exact h_eq ▸ (hw1.sub hw2)
  have hw_anti : AntitoneOn w (Set.Ici T) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici T)
    · intro t ht
      exact (hw_deriv t ht).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      exact (hw_deriv t ht.le).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      have ht_pos : 0 < t := lt_trans hT_pos ht
      rw [(hw_deriv t ht.le).deriv]
      apply mul_nonpos_of_nonneg_of_nonpos (Real.rpow_nonneg ht_pos.le _)
      have hineq := hu_ineq t ht_pos
      have hbd := hT_bound t ht.le (x t)
      have hcomb : deriv u t + μ / t * u t ≤ ε / t := le_trans hineq hbd
      have hmul : t * (deriv u t + μ / t * u t) ≤ t * (ε / t) :=
        mul_le_mul_of_nonneg_left hcomb ht_pos.le
      have : t * deriv u t + μ * u t ≤ ε := by
        calc t * deriv u t + μ * u t
            = t * (deriv u t + μ / t * u t) := by field_simp
          _ ≤ t * (ε / t) := hmul
          _ = ε := by field_simp
      linarith
  have htend_rpow :
      Filter.Tendsto (fun t : ℝ => (T / t) ^ μ * u T) Filter.atTop (nhds 0) := by
    have hdiv : Filter.Tendsto (fun t : ℝ => T / t) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop Filter.tendsto_id
    have hpow : Filter.Tendsto (fun t : ℝ => (T / t) ^ μ) Filter.atTop (nhds ((0 : ℝ) ^ μ)) :=
      (Real.continuousAt_rpow_const 0 μ (Or.inr hμ.le)).tendsto.comp hdiv
    rw [Real.zero_rpow hμ.ne'] at hpow
    simpa using hpow.mul_const (u T)
  rw [Metric.tendsto_atTop] at htend_rpow
  obtain ⟨N, hN⟩ := htend_rpow (ε / μ) (div_pos hε hμ)
  refine ⟨max T N, fun t ht => ?_⟩
  have htT : T ≤ t := le_trans (le_max_left _ _) ht
  have htN : N ≤ t := le_trans (le_max_right _ _) ht
  have ht_pos : 0 < t := lt_of_lt_of_le hT_pos htT
  have hw_le : w t ≤ w T := hw_anti (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr htT) htT
  have hwT_le : w T ≤ T ^ μ * u T := by
    change T ^ μ * u T - (ε / μ) * T ^ μ ≤ T ^ μ * u T
    have : 0 ≤ (ε / μ) * T ^ μ := by positivity
    linarith
  have hwt_bound : t ^ μ * u t ≤ T ^ μ * u T + (ε / μ) * t ^ μ := by
    change t ^ μ * u t - (ε / μ) * t ^ μ ≤ _ at hw_le
    linarith
  have htμ_pos : 0 < t ^ μ := Real.rpow_pos_of_pos ht_pos μ
  have hu_t : u t ≤ (T / t) ^ μ * u T + ε / μ := by
    rw [Real.div_rpow hT_pos.le ht_pos.le]
    rw [← mul_le_mul_iff_left₀ htμ_pos]
    calc u t * t ^ μ
        = t ^ μ * u t := by ring
      _ ≤ T ^ μ * u T + (ε / μ) * t ^ μ := hwt_bound
      _ = (T ^ μ / t ^ μ * u T + ε / μ) * t ^ μ := by field_simp
  have hNt := hN t htN
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg (div_nonneg hT_pos.le ht_pos.le) _) (mul_nonneg (by positivity) (sq_nonneg _)))] at hNt
  change (T / t) ^ μ * u T < ε / μ at hNt
  have hu_lt : u t < 2 * (ε / μ) := by linarith
  have h_norm_sq : ‖x t - xs‖ ^ 2 < δ ^ 2 := by
    change (1 / 2 : ℝ) * ‖x t - xs‖ ^ 2 < 2 * (ε / μ) at hu_lt
    have : 4 * (ε / μ) = δ ^ 2 := by
      dsimp [ε]
      field_simp
    linarith
  rw [dist_eq_norm]
  nlinarith [norm_nonneg (x t - xs)]
