import OMAStatements.S_mo_369299

open Set Topology
open scoped NNReal

section Helpers

private lemma gronwall_integral {E : Type*} [NormedAddCommGroup E]
    {τ A K : ℝ} (hτ : 0 < τ) (_hA : 0 ≤ A) (hK : 0 ≤ K)
    {f : Icc (0 : ℝ) τ → E} (hf_cont : Continuous f)
    (hf_bound : ∀ t : Icc (0 : ℝ) τ,
      ‖f t‖ ≤ A + K * ∫ s in (0 : ℝ)..(t : ℝ), ‖f (projIcc 0 τ hτ.le s)‖) :
    ∀ t : Icc (0 : ℝ) τ, ‖f t‖ ≤ Real.exp ((K + 1) * τ) * (K + 1) * A := by
  let L : ℝ := K + 1
  have hL : 0 < L := by linarith
  let g : Icc (0 : ℝ) τ → ℝ := fun t => Real.exp (-L * (t : ℝ)) * ‖f t‖
  have hg_cont : Continuous g :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_subtype_val)).mul hf_cont.norm)
  have hne : (univ : Set (Icc (0 : ℝ) τ)).Nonempty := ⟨⟨0, left_mem_Icc.mpr hτ.le⟩, mem_univ _⟩
  obtain ⟨t_star, _, ht_max⟩ := isCompact_univ.exists_isMaxOn hne hg_cont.continuousOn
  let M : ℝ := g t_star
  have hM_nonneg : 0 ≤ M := by
    have h0 : 0 ≤ g ⟨0, left_mem_Icc.mpr hτ.le⟩ :=
      mul_nonneg (Real.exp_pos _).le (norm_nonneg _)
    exact h0.trans (ht_max (mem_univ _))
  have hf_le_exp : ∀ s : Icc (0 : ℝ) τ, ‖f s‖ ≤ M * Real.exp (L * (s : ℝ)) := by
    intro s
    have hgs : g s ≤ M := ht_max (mem_univ s)
    have hexp_pos : 0 < Real.exp (L * (s : ℝ)) := Real.exp_pos _
    calc ‖f s‖ = Real.exp (L * (s : ℝ)) * g s := by
          dsimp [g]
          rw [← mul_assoc, ← Real.exp_add]
          simp
      _ ≤ Real.exp (L * (s : ℝ)) * M := mul_le_mul_of_nonneg_left hgs hexp_pos.le
      _ = M * Real.exp (L * (s : ℝ)) := mul_comm _ _
  have hcont_left : Continuous (fun s : ℝ => ‖f (projIcc 0 τ hτ.le s)‖) :=
    (hf_cont.comp (continuous_projIcc (h := hτ.le))).norm
  have hcont_right : Continuous (fun s : ℝ => M * Real.exp (L * s)) :=
    continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))
  have hint_le : ∫ s in (0 : ℝ)..(t_star : ℝ), ‖f (projIcc 0 τ hτ.le s)‖ ≤
      ∫ s in (0 : ℝ)..(t_star : ℝ), M * Real.exp (L * s) := by
    refine intervalIntegral.integral_mono_on t_star.2.1 (hcont_left.intervalIntegrable 0 (t_star : ℝ))
      (hcont_right.intervalIntegrable 0 (t_star : ℝ)) (fun s hs => ?_)
    have hs_mem : s ∈ Icc (0 : ℝ) τ := ⟨hs.1, hs.2.trans t_star.2.2⟩
    simpa [projIcc_of_mem hτ.le hs_mem] using hf_le_exp ⟨s, hs_mem⟩
  have hint_eval : ∫ s in (0 : ℝ)..(t_star : ℝ), M * Real.exp (L * s) =
      M * Real.exp (L * (t_star : ℝ)) / L - M / L := by
    have hderiv : ∀ s ∈ uIcc (0 : ℝ) (t_star : ℝ),
        HasDerivAt (fun x => M * Real.exp (L * x) / L) (M * Real.exp (L * s)) s := by
      intro s _
      have he : HasDerivAt (fun x => Real.exp (L * x)) (L * Real.exp (L * s)) s := by
        simpa [mul_comm] using ((hasDerivAt_id s).const_mul L).exp
      exact ((he.const_mul M).div_const L).congr_deriv (by field_simp [hL.ne'])
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (hcont_right.intervalIntegrable 0 (t_star : ℝ))]
    simp [mul_zero]
  have hint_upper : ∫ s in (0 : ℝ)..(t_star : ℝ), ‖f (projIcc 0 τ hτ.le s)‖ ≤
      M * Real.exp (L * (t_star : ℝ)) / L := by
    have hML : 0 ≤ M / L := div_nonneg hM_nonneg hL.le
    linarith [hint_le, hint_eval]
  have hstar_bound : M * Real.exp (L * (t_star : ℝ)) ≤
      A + K * (M * Real.exp (L * (t_star : ℝ)) / L) := by
    have heq : ‖f t_star‖ = M * Real.exp (L * (t_star : ℝ)) := by
      have hexp0 : L * (t_star : ℝ) + -L * (t_star : ℝ) = 0 := by ring
      calc ‖f t_star‖ = Real.exp (L * (t_star : ℝ)) * (Real.exp (-L * (t_star : ℝ)) * ‖f t_star‖) := by
            rw [← mul_assoc, ← Real.exp_add, hexp0, Real.exp_zero, one_mul]
        _ = M * Real.exp (L * (t_star : ℝ)) := mul_comm _ _
    calc M * Real.exp (L * (t_star : ℝ)) = ‖f t_star‖ := heq.symm
      _ ≤ A + K * ∫ s in (0 : ℝ)..(t_star : ℝ), ‖f (projIcc 0 τ hτ.le s)‖ := hf_bound t_star
      _ ≤ A + K * (M * Real.exp (L * (t_star : ℝ)) / L) :=
        add_le_add_right (mul_le_mul_of_nonneg_left hint_upper hK) A
  have hexp_ge1 : 1 ≤ Real.exp (L * (t_star : ℝ)) :=
    Real.one_le_exp (mul_nonneg hL.le t_star.2.1)
  have hM_le : M ≤ L * A := by
    have h1 : (1 - K / L) * (M * Real.exp (L * (t_star : ℝ))) ≤ A := by
      have : (1 - K / L) * (M * Real.exp (L * (t_star : ℝ))) =
          M * Real.exp (L * (t_star : ℝ)) - K * (M * Real.exp (L * (t_star : ℝ)) / L) := by
        ring
      linarith
    have h1KL : 1 - K / L = 1 / L := by
      dsimp [L]
      field_simp [hL.ne']
      ring
    rw [h1KL] at h1
    have hM_le_exp : M ≤ M * Real.exp (L * (t_star : ℝ)) :=
      le_mul_of_one_le_right hM_nonneg hexp_ge1
    have h2 : M / L ≤ M * Real.exp (L * (t_star : ℝ)) / L :=
      div_le_div_of_nonneg_right hM_le_exp hL.le
    have h3 : (1 / L) * (M * Real.exp (L * (t_star : ℝ))) = M * Real.exp (L * (t_star : ℝ)) / L := by
      ring
    rw [h3] at h1
    have hML : M / L ≤ A := h2.trans h1
    rw [mul_comm L A]
    exact (div_le_iff₀ hL).mp hML
  intro t
  have hLt : L * (t : ℝ) ≤ L * τ := mul_le_mul_of_nonneg_left t.2.2 hL.le
  have hexp_t : Real.exp (L * (t : ℝ)) ≤ Real.exp (L * τ) := Real.exp_le_exp.mpr hLt
  calc ‖f t‖ ≤ M * Real.exp (L * (t : ℝ)) := hf_le_exp t
    _ ≤ M * Real.exp (L * τ) := mul_le_mul_of_nonneg_left hexp_t hM_nonneg
    _ ≤ (L * A) * Real.exp (L * τ) := mul_le_mul_of_nonneg_right hM_le (Real.exp_pos _).le
    _ = Real.exp ((K + 1) * τ) * (K + 1) * A := by dsimp [L]; ring

private lemma continuous_eval_v {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {τ : ℝ} {v : E → C(Icc (0 : ℝ) τ, E)} {K : ℝ≥0} (hLip : LipschitzWith K v) :
    Continuous (fun p : Icc (0 : ℝ) τ × E => v p.2 p.1) := by
  rw [Metric.continuous_iff]
  intro ⟨t₀, z₀⟩ ε hε
  have hcont_t : Continuous (v z₀) := (v z₀).continuous
  rw [Metric.continuous_iff] at hcont_t
  obtain ⟨δ₁, hδ₁, hball₁⟩ := hcont_t t₀ (ε / 2) (half_pos hε)
  have hK1 : (0 : ℝ) < (K : ℝ) + 1 := by positivity
  let δ₂ : ℝ := ε / (2 * ((K : ℝ) + 1))
  have hδ₂ : 0 < δ₂ := div_pos hε (by positivity)
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun ⟨t, z⟩ hdist => ?_⟩
  have ht_dist : dist t t₀ < δ₁ :=
    (max_lt_iff.mp (lt_of_lt_of_le hdist (min_le_left _ _))).1
  have hz_dist : dist z z₀ < δ₂ :=
    (max_lt_iff.mp (lt_of_lt_of_le hdist (min_le_right _ _))).2
  have h1 : dist (v z t) (v z₀ t) ≤ (K : ℝ) * dist z z₀ := by
    calc dist (v z t) (v z₀ t) = ‖(v z - v z₀) t‖ := by simp [dist_eq_norm]
      _ ≤ ‖v z - v z₀‖ := ContinuousMap.norm_coe_le_norm _ t
      _ = dist (v z) (v z₀) := (dist_eq_norm _ _).symm
      _ ≤ (K : ℝ) * dist z z₀ := hLip.dist_le_mul z z₀
  have h1' : dist (v z t) (v z₀ t) < ε / 2 := by
    calc dist (v z t) (v z₀ t) ≤ (K : ℝ) * dist z z₀ := h1
      _ ≤ ((K : ℝ) + 1) * dist z z₀ := by nlinarith [dist_nonneg (x := z) (y := z₀)]
      _ < ((K : ℝ) + 1) * δ₂ := mul_lt_mul_of_pos_left hz_dist hK1
      _ = ε / 2 := by dsimp [δ₂]; field_simp [hK1.ne']
  have h2 : dist (v z₀ t) (v z₀ t₀) < ε / 2 := hball₁ t ht_dist
  have htri : dist (v z t) (v z₀ t₀) < ε :=
    (dist_triangle (v z t) (v z₀ t) (v z₀ t₀)).trans_lt (by linarith)
  simpa using htri

private lemma norm_fderiv_v_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {τ : ℝ} {v : E → C(Icc (0 : ℝ) τ, E)} {K : ℝ≥0} (hLip : LipschitzWith K v)
    (hcd : ∀ t : Icc (0 : ℝ) τ, ContDiff ℝ 1 (fun z : E => v z t))
    (t : Icc (0 : ℝ) τ) (z : E) :
    ‖fderiv ℝ (fun w => v w t) z‖ ≤ (K : ℝ) := by
  refine ContinuousLinearMap.opNorm_le_bound _ K.coe_nonneg (fun h => ?_)
  have hfderiv : HasFDerivAt (fun w => v w t) (fderiv ℝ (fun w => v w t) z) (z + (0 : ℝ) • h) := by
    simpa using ((hcd t).differentiable (by decide) z).hasFDerivAt
  have hline : HasDerivAt (fun r : ℝ => z + r • h) h 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const h).const_add z
  have hcomp : HasDerivAt (fun r : ℝ => v (z + r • h) t) (fderiv ℝ (fun w => v w t) z h) 0 := by
    simpa only [Function.comp_def] using hfderiv.comp_hasDerivAt 0 hline
  have htend : Filter.Tendsto (fun r : ℝ => ‖r⁻¹ • (v (z + r • h) t - v z t)‖) (𝓝[>] (0 : ℝ))
      (𝓝 ‖fderiv ℝ (fun w => v w t) z h‖) := by
    simpa [zero_add] using hcomp.tendsto_slope_zero_right.norm
  have hbound : ∀ᶠ r in 𝓝[>] (0 : ℝ), ‖r⁻¹ • (v (z + r • h) t - v z t)‖ ≤ (K : ℝ) * ‖h‖ := by
    refine eventually_nhdsWithin_of_forall (fun r (hr : 0 < r) => ?_)
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le)]
    have hdiff : ‖v (z + r • h) t - v z t‖ ≤ (K : ℝ) * (r * ‖h‖) := by
      calc ‖v (z + r • h) t - v z t‖ ≤ ‖v (z + r • h) - v z‖ :=
            ContinuousMap.norm_coe_le_norm (v (z + r • h) - v z) t
        _ = dist (v (z + r • h)) (v z) := (dist_eq_norm _ _).symm
        _ ≤ (K : ℝ) * dist (z + r • h) z := hLip.dist_le_mul _ _
        _ = (K : ℝ) * (r * ‖h‖) := by
            rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr.le]
    calc r⁻¹ * ‖v (z + r • h) t - v z t‖ ≤ r⁻¹ * ((K : ℝ) * (r * ‖h‖)) :=
          mul_le_mul_of_nonneg_left hdiff (inv_nonneg.mpr hr.le)
      _ = (K : ℝ) * ‖h‖ := by field_simp [hr.ne']
  exact le_of_tendsto htend hbound

private lemma uniform_fderiv_along_path {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {τ : ℝ} (hτ : 0 < τ) (v : E → C(Icc (0 : ℝ) τ, E))
    (hΦ : Continuous (fun p : Icc (0 : ℝ) τ × E => fderiv ℝ (fun z => v z p.1) p.2))
    (γ : C(Icc (0 : ℝ) τ, E)) {ε' : ℝ} (hε' : 0 < ε') :
    ∃ η : ℝ, 0 < η ∧ ∀ (t : Icc (0 : ℝ) τ) (z : E), ‖z - γ t‖ < η →
      ‖fderiv ℝ (fun w => v w t) z - fderiv ℝ (fun w => v w t) (γ t)‖ ≤ ε' := by
  let Φ : Icc (0 : ℝ) τ × E → (E →L[ℝ] E) := fun p => fderiv ℝ (fun z => v z p.1) p.2
  have hcover_ex : ∀ t₀ : Icc (0 : ℝ) τ,
      ∃ r₁ r₂ : ℝ, 0 < r₁ ∧ 0 < r₂ ∧
        (∀ (t : Icc (0 : ℝ) τ) (z : E), dist t t₀ < r₁ → dist z (γ t₀) < r₁ →
          dist (Φ (t, z)) (Φ (t₀, γ t₀)) < ε' / 2) ∧
        (∀ t : Icc (0 : ℝ) τ, dist t t₀ < r₂ → dist (γ t) (γ t₀) < r₁ / 2) := by
    intro t₀
    have hΦ' := Metric.continuous_iff.mp hΦ (t₀, γ t₀) (ε' / 2) (half_pos hε')
    obtain ⟨r₁, hr₁, hball₁⟩ := hΦ'
    have hγ' := Metric.continuous_iff.mp γ.continuous t₀ (r₁ / 2) (half_pos hr₁)
    obtain ⟨r₂, hr₂, hball₂⟩ := hγ'
    refine ⟨r₁, r₂, hr₁, hr₂, fun t z ht hz => hball₁ (t, z) ?_, hball₂⟩
    exact max_lt ht hz
  choose r₁ r₂ hr₁ hr₂ hΦ_ball hγ_ball using hcover_ex
  let ρ : Icc (0 : ℝ) τ → ℝ := fun t₀ => min (r₁ t₀ / 2) (r₂ t₀)
  have hρ_pos : ∀ t₀, 0 < ρ t₀ := fun t₀ => lt_min (half_pos (hr₁ t₀)) (hr₂ t₀)
  have hopen : ∀ t₀, IsOpen (Metric.ball t₀ (ρ t₀)) := fun _ => Metric.isOpen_ball
  have hcov : (univ : Set (Icc (0 : ℝ) τ)) ⊆ ⋃ t₀, Metric.ball t₀ (ρ t₀) :=
    fun t _ => mem_iUnion.mpr ⟨t, Metric.mem_ball_self (hρ_pos t)⟩
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover _ hopen hcov
  have hs_ne : s.Nonempty := by
    have hmem := hs (mem_univ (⟨0, left_mem_Icc.mpr hτ.le⟩ : Icc (0 : ℝ) τ))
    simp only [mem_iUnion, exists_prop] at hmem
    obtain ⟨t₀, ht₀, _⟩ := hmem
    exact ⟨t₀, ht₀⟩
  let η : ℝ := s.inf' hs_ne (fun t₀ => r₁ t₀ / 2)
  have hη_pos : 0 < η := by
    rw [Finset.lt_inf'_iff]
    intro t₀ _
    exact half_pos (hr₁ t₀)
  refine ⟨η, hη_pos, fun t z hz => ?_⟩
  have hmem := hs (mem_univ t)
  simp only [mem_iUnion, exists_prop] at hmem
  obtain ⟨t₀, ht₀s, ht_ball⟩ := hmem
  rw [Metric.mem_ball] at ht_ball
  have ht_r1 : dist t t₀ < r₁ t₀ :=
    lt_of_lt_of_le (lt_of_lt_of_le ht_ball (min_le_left _ _)) (by linarith [hr₁ t₀])
  have ht_r2 : dist t t₀ < r₂ t₀ := lt_of_lt_of_le ht_ball (min_le_right _ _)
  have hγt_dist : dist (γ t) (γ t₀) < r₁ t₀ / 2 := hγ_ball t₀ t ht_r2
  have hη_le : η ≤ r₁ t₀ / 2 := Finset.inf'_le _ ht₀s
  have hz_dist : dist z (γ t₀) < r₁ t₀ := by
    have hz' : dist z (γ t) < r₁ t₀ / 2 := lt_of_lt_of_le (by simpa [dist_eq_norm] using hz) hη_le
    exact (dist_triangle _ _ _).trans_lt (by linarith)
  have hΦ1 : dist (Φ (t, z)) (Φ (t₀, γ t₀)) < ε' / 2 := hΦ_ball t₀ t z ht_r1 hz_dist
  have hΦ2 : dist (Φ (t, γ t)) (Φ (t₀, γ t₀)) < ε' / 2 :=
    hΦ_ball t₀ t (γ t) ht_r1 (lt_trans hγt_dist (by linarith [hr₁ t₀]))
  have hΦ_tri : dist (Φ (t, z)) (Φ (t, γ t)) < ε' :=
    (dist_triangle_right (Φ (t, z)) (Φ (t, γ t)) (Φ (t₀, γ t₀))).trans_lt (by linarith)
  exact (by simpa [dist_eq_norm, Φ] using hΦ_tri.le)

end Helpers

theorem OMA.solution : type_of% @OMA.S_mo_369299.main := by
  intro E _ _ _ τ hτ v ⟨K, hLip⟩ hcd hΦ X Y c hX hY x
  have hK : 0 ≤ (K : ℝ) := K.coe_nonneg
  have hv_cont : Continuous (fun p : Icc (0 : ℝ) τ × E => v p.2 p.1) := continuous_eval_v hLip
  -- Step 1: Build D : E →L[ℝ] C(Icc 0 τ, E) with D h t = Y x t h
  let D_lin : E →ₗ[ℝ] C(Icc (0 : ℝ) τ, E) :=
    { toFun := fun h => ⟨fun t => Y x t h, (ContinuousLinearMap.apply ℝ E h).continuous.comp (Y x).continuous⟩
      map_add' := fun h₁ h₂ => by ext t; exact map_add (Y x t) h₁ h₂
      map_smul' := fun r h => by ext t; exact map_smul (Y x t) r h }
  have hY_cont : Continuous (fun t : Icc (0 : ℝ) τ => ‖Y x t‖) := (Y x).continuous.norm
  have hne_Icc : (univ : Set (Icc (0 : ℝ) τ)).Nonempty := ⟨⟨0, left_mem_Icc.mpr hτ.le⟩, mem_univ _⟩
  obtain ⟨t_M, _, ht_M⟩ := isCompact_univ.exists_isMaxOn hne_Icc hY_cont.continuousOn
  let M_Y : ℝ := ‖Y x t_M‖
  have hM_Y_nonneg : 0 ≤ M_Y := norm_nonneg _
  have hD_bound : ∀ h : E, ‖D_lin h‖ ≤ M_Y * ‖h‖ := by
    intro h
    refine ContinuousMap.norm_le _ (mul_nonneg hM_Y_nonneg (norm_nonneg h)) |>.mpr (fun t => ?_)
    calc ‖D_lin h t‖ = ‖Y x t h‖ := rfl
      _ ≤ ‖Y x t‖ * ‖h‖ := ContinuousLinearMap.le_opNorm (Y x t) h
      _ ≤ M_Y * ‖h‖ := mul_le_mul_of_nonneg_right (ht_M (mem_univ t)) (norm_nonneg h)
  let D : E →L[ℝ] C(Icc (0 : ℝ) τ, E) := D_lin.mkContinuous M_Y hD_bound
  refine ⟨D, ?_, fun h t => rfl⟩
  -- Step 2: Prove HasFDerivAt X D x via isLittleO
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro ε hε
  let C_G : ℝ := Real.exp (((K : ℝ) + 1) * τ) * ((K : ℝ) + 1)
  have hC_G_pos : 0 < C_G := by positivity
  let ε' : ℝ := ε / (C_G * τ * C_G + 1)
  have hε' : 0 < ε' := div_pos hε (by positivity)
  obtain ⟨η, hη_pos, hη⟩ := uniform_fderiv_along_path hτ v hΦ (X x) hε'
  let δ : ℝ := η / (C_G + 1)
  have hδ_pos : 0 < δ := div_pos hη_pos (by positivity)
  rw [Metric.eventually_nhds_iff]
  refine ⟨δ, hδ_pos, fun {h} hh => ?_⟩
  have hh_norm : ‖h‖ < δ := by simpa [dist_zero_right] using hh
  -- Continuity of s ↦ v (X y (c s)) (c s)
  have hc_cont : Continuous c := continuous_projIcc (h := hτ.le)
  have hvX_cont : ∀ y : E, Continuous (fun s : ℝ => v (X y (c s)) (c s)) := fun y =>
    hv_cont.comp (hc_cont.prodMk ((X y).continuous.comp hc_cont))
  -- Step 2a: Grönwall bound on Δ(t) := X (x + h) t - X x t
  let Δ : Icc (0 : ℝ) τ → E := fun t => X (x + h) t - X x t
  have hΔ_cont : Continuous Δ := (X (x + h)).continuous.sub (X x).continuous
  have hΔ_bound : ∀ t : Icc (0 : ℝ) τ,
      ‖Δ t‖ ≤ ‖h‖ + (K : ℝ) * ∫ s in (0 : ℝ)..(t : ℝ), ‖Δ (c s)‖ := by
    intro t
    have heq : Δ t = h + ∫ s in (0 : ℝ)..(t : ℝ), (v (X (x + h) (c s)) (c s) - v (X x (c s)) (c s)) := by
      dsimp [Δ]
      rw [hX (x + h) t, hX x t, intervalIntegral.integral_sub
        ((hvX_cont (x + h)).intervalIntegrable 0 (t : ℝ)) ((hvX_cont x).intervalIntegrable 0 (t : ℝ))]
      abel
    rw [heq]
    refine (norm_add_le _ _).trans (add_le_add_right ?_ ‖h‖)
    have hint_le : ‖∫ s in (0 : ℝ)..(t : ℝ), (v (X (x + h) (c s)) (c s) - v (X x (c s)) (c s))‖ ≤
        ∫ s in (0 : ℝ)..(t : ℝ), ‖v (X (x + h) (c s)) (c s) - v (X x (c s)) (c s)‖ :=
      intervalIntegral.norm_integral_le_integral_norm t.2.1
    have hcont_diff : Continuous (fun s : ℝ => ‖v (X (x + h) (c s)) (c s) - v (X x (c s)) (c s)‖) :=
      ((hvX_cont (x + h)).sub (hvX_cont x)).norm
    have hcont_Δ : Continuous (fun s : ℝ => (K : ℝ) * ‖Δ (c s)‖) :=
      continuous_const.mul (hΔ_cont.comp hc_cont).norm
    have hint_mono : ∫ s in (0 : ℝ)..(t : ℝ), ‖v (X (x + h) (c s)) (c s) - v (X x (c s)) (c s)‖ ≤
        ∫ s in (0 : ℝ)..(t : ℝ), (K : ℝ) * ‖Δ (c s)‖ := by
      refine intervalIntegral.integral_mono_on t.2.1 (hcont_diff.intervalIntegrable 0 (t : ℝ))
        (hcont_Δ.intervalIntegrable 0 (t : ℝ)) (fun s _ => ?_)
      calc ‖v (X (x + h) (c s)) (c s) - v (X x (c s)) (c s)‖
          ≤ ‖v (X (x + h) (c s)) - v (X x (c s))‖ :=
            ContinuousMap.norm_coe_le_norm (v (X (x + h) (c s)) - v (X x (c s))) (c s)
        _ = dist (v (X (x + h) (c s))) (v (X x (c s))) := (dist_eq_norm _ _).symm
        _ ≤ (K : ℝ) * dist (X (x + h) (c s)) (X x (c s)) := hLip.dist_le_mul _ _
        _ = (K : ℝ) * ‖Δ (c s)‖ := by rw [dist_eq_norm]
    calc ‖∫ s in (0 : ℝ)..(t : ℝ), (v (X (x + h) (c s)) (c s) - v (X x (c s)) (c s))‖
        ≤ ∫ s in (0 : ℝ)..(t : ℝ), (K : ℝ) * ‖Δ (c s)‖ := hint_le.trans hint_mono
      _ = (K : ℝ) * ∫ s in (0 : ℝ)..(t : ℝ), ‖Δ (c s)‖ := intervalIntegral.integral_const_mul _ _
  have hΔ_gronwall : ∀ t : Icc (0 : ℝ) τ, ‖Δ t‖ ≤ C_G * ‖h‖ :=
    gronwall_integral hτ (norm_nonneg h) hK hΔ_cont hΔ_bound
  have hΔ_lt_η : ∀ t : Icc (0 : ℝ) τ, ‖Δ t‖ < η := fun t => by
    calc ‖Δ t‖ ≤ C_G * ‖h‖ := hΔ_gronwall t
      _ ≤ (C_G + 1) * ‖h‖ := by nlinarith [norm_nonneg h]
      _ < (C_G + 1) * δ := mul_lt_mul_of_pos_left hh_norm (by positivity)
      _ = η := by dsimp [δ]; field_simp [(by positivity : (0 : ℝ) < C_G + 1).ne']
  -- Step 2b: Taylor remainder bound for v along X x + θ Δ
  have hTaylor : ∀ t : Icc (0 : ℝ) τ,
      ‖v (X (x + h) t) t - v (X x t) t - (fderiv ℝ (fun w => v w t) (X x t)) (Δ t)‖ ≤
        ε' * ‖Δ t‖ := by
    intro t
    let z₀ : E := X x t
    let d : E := Δ t
    let Φt : E → (E →L[ℝ] E) := fun w => fderiv ℝ (fun z => v z t) w
    let γ : ℝ → E := fun θ => v (z₀ + θ • d) t - θ • (Φt z₀ d)
    have hγ_deriv : ∀ θ : ℝ, HasDerivAt γ (Φt (z₀ + θ • d) d - Φt z₀ d) θ := by
      intro θ
      have hfderiv : HasFDerivAt (fun w => v w t) (Φt (z₀ + θ • d)) (z₀ + θ • d) :=
        ((hcd t).differentiable (by decide) _).hasFDerivAt
      have hline : HasDerivAt (fun r : ℝ => z₀ + r • d) d θ := by
        simpa using ((hasDerivAt_id θ).smul_const d).const_add z₀
      have h1 : HasDerivAt (fun r : ℝ => v (z₀ + r • d) t) (Φt (z₀ + θ • d) d) θ := by
        simpa only [Function.comp_def] using hfderiv.comp_hasDerivAt θ hline
      have h2 : HasDerivAt (fun r : ℝ => r • (Φt z₀ d)) (Φt z₀ d) θ := by
        simpa using (hasDerivAt_id θ).smul_const (Φt z₀ d)
      exact h1.sub h2
    have hγ'_cont : Continuous (fun θ : ℝ => Φt (z₀ + θ • d) d - Φt z₀ d) := by
      have hΦt_cont : Continuous Φt := hΦ.comp (continuous_const.prodMk continuous_id)
      have hline_cont : Continuous (fun θ : ℝ => z₀ + θ • d) :=
        continuous_const.add (continuous_id.smul continuous_const)
      exact ((hΦt_cont.comp hline_cont).clm_apply continuous_const).sub continuous_const
    have hint : ∫ θ in (0 : ℝ)..1, (Φt (z₀ + θ • d) d - Φt z₀ d) = γ 1 - γ 0 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ => hγ_deriv θ)
        (hγ'_cont.intervalIntegrable 0 1)
    have hγ10 : γ 1 - γ 0 = v (X (x + h) t) t - v (X x t) t - Φt z₀ d := by
      dsimp [γ, z₀, d, Δ]
      simp only [one_smul, zero_smul, add_zero, sub_zero, add_sub_cancel]
      abel
    rw [← hγ10, ← hint]
    have hnorm_θ : ∀ θ ∈ uIoc (0 : ℝ) 1, ‖Φt (z₀ + θ • d) d - Φt z₀ d‖ ≤ ε' * ‖d‖ := by
      intro θ hθ
      rw [uIoc_of_le zero_le_one] at hθ
      have hdist : ‖(z₀ + θ • d) - z₀‖ < η := by
        rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hθ.1.le]
        exact (mul_le_of_le_one_left (norm_nonneg d) hθ.2).trans_lt (hΔ_lt_η t)
      have hΦ_bound : ‖Φt (z₀ + θ • d) - Φt z₀‖ ≤ ε' := hη t (z₀ + θ • d) hdist
      calc ‖Φt (z₀ + θ • d) d - Φt z₀ d‖ = ‖(Φt (z₀ + θ • d) - Φt z₀) d‖ := by simp
        _ ≤ ‖Φt (z₀ + θ • d) - Φt z₀‖ * ‖d‖ := ContinuousLinearMap.le_opNorm _ d
        _ ≤ ε' * ‖d‖ := mul_le_mul_of_nonneg_right hΦ_bound (norm_nonneg d)
    simpa using intervalIntegral.norm_integral_le_of_norm_le_const hnorm_θ
  -- Step 2c: Grönwall bound on remainder R(t) := X (x + h) t - X x t - Y x t h
  let R : Icc (0 : ℝ) τ → E := fun t => X (x + h) t - X x t - Y x t h
  have hR_cont : Continuous R :=
    hΔ_cont.sub ((ContinuousLinearMap.apply ℝ E h).continuous.comp (Y x).continuous)
  have hL_cont : Continuous (fun s : ℝ =>
      (fderiv ℝ (fun z => v z (c s)) (X x (c s))).comp (Y x (c s))) := by
    have h1 : Continuous (fun s : ℝ => fderiv ℝ (fun z => v z (c s)) (X x (c s))) :=
      hΦ.comp (hc_cont.prodMk ((X x).continuous.comp hc_cont))
    have h2 : Continuous (fun s : ℝ => Y x (c s)) := (Y x).continuous.comp hc_cont
    exact h1.clm_comp h2
  have hR_bound : ∀ t : Icc (0 : ℝ) τ,
      ‖R t‖ ≤ (τ * ε' * C_G * ‖h‖) + (K : ℝ) * ∫ s in (0 : ℝ)..(t : ℝ), ‖R (c s)‖ := by
    intro t
    have hYh : Y x t h = h + ∫ s in (0 : ℝ)..(t : ℝ),
        (fderiv ℝ (fun z => v z (c s)) (X x (c s))) (Y x (c s) h) := by
      rw [hY x t]
      change ContinuousLinearMap.id ℝ E h + (ContinuousLinearMap.apply ℝ E h)
        (∫ s in (0 : ℝ)..(t : ℝ), (fderiv ℝ (fun z => v z (c s)) (X x (c s))).comp (Y x (c s))) = _
      rw [ContinuousLinearMap.id_apply, ← (ContinuousLinearMap.apply ℝ E h).intervalIntegral_comp_comm
        (hL_cont.intervalIntegrable 0 (t : ℝ))]
      rfl
    have heq : R t = ∫ s in (0 : ℝ)..(t : ℝ),
        (v (X (x + h) (c s)) (c s) - v (X x (c s)) (c s) -
          (fderiv ℝ (fun z => v z (c s)) (X x (c s))) (Y x (c s) h)) := by
      dsimp [R]
      rw [hX (x + h) t, hX x t, hYh]
      have hint_lin : Continuous (fun s : ℝ =>
          (fderiv ℝ (fun z => v z (c s)) (X x (c s))) (Y x (c s) h)) :=
        (ContinuousLinearMap.apply ℝ E h).continuous.comp hL_cont
      have hsub1 := intervalIntegral.integral_sub
        (f := fun s => v (X (x + h) (c s)) (c s)) (g := fun s => v (X x (c s)) (c s))
        ((hvX_cont (x + h)).intervalIntegrable (μ := MeasureTheory.volume) 0 (t : ℝ))
        ((hvX_cont x).intervalIntegrable (μ := MeasureTheory.volume) 0 (t : ℝ))
      have hsub2 := intervalIntegral.integral_sub
        (f := fun s => v (X (x + h) (c s)) (c s) - v (X x (c s)) (c s))
        (g := fun s => (fderiv ℝ (fun z => v z (c s)) (X x (c s))) (Y x (c s) h))
        (((hvX_cont (x + h)).sub (hvX_cont x)).intervalIntegrable (μ := MeasureTheory.volume) 0 (t : ℝ))
        (hint_lin.intervalIntegrable (μ := MeasureTheory.volume) 0 (t : ℝ))
      rw [hsub2, hsub1]
      abel
    rw [heq]
    have hint_norm : ‖∫ s in (0 : ℝ)..(t : ℝ),
          (v (X (x + h) (c s)) (c s) - v (X x (c s)) (c s) -
            (fderiv ℝ (fun z => v z (c s)) (X x (c s))) (Y x (c s) h))‖ ≤
        ∫ s in (0 : ℝ)..(t : ℝ),
          ‖v (X (x + h) (c s)) (c s) - v (X x (c s)) (c s) -
            (fderiv ℝ (fun z => v z (c s)) (X x (c s))) (Y x (c s) h)‖ :=
      intervalIntegral.norm_integral_le_integral_norm t.2.1
    have hcont_left : Continuous (fun s : ℝ =>
        ‖v (X (x + h) (c s)) (c s) - v (X x (c s)) (c s) -
          (fderiv ℝ (fun z => v z (c s)) (X x (c s))) (Y x (c s) h)‖) := by
      have hint_lin : Continuous (fun s : ℝ =>
          (fderiv ℝ (fun z => v z (c s)) (X x (c s))) (Y x (c s) h)) :=
        (ContinuousLinearMap.apply ℝ E h).continuous.comp hL_cont
      exact (((hvX_cont (x + h)).sub (hvX_cont x)).sub hint_lin).norm
    have hcont_right : Continuous (fun s : ℝ => ε' * C_G * ‖h‖ + (K : ℝ) * ‖R (c s)‖) :=
      continuous_const.add (continuous_const.mul (hR_cont.comp hc_cont).norm)
    have hint_mono : ∫ s in (0 : ℝ)..(t : ℝ),
          ‖v (X (x + h) (c s)) (c s) - v (X x (c s)) (c s) -
            (fderiv ℝ (fun z => v z (c s)) (X x (c s))) (Y x (c s) h)‖ ≤
        ∫ s in (0 : ℝ)..(t : ℝ), (ε' * C_G * ‖h‖ + (K : ℝ) * ‖R (c s)‖) := by
      refine intervalIntegral.integral_mono_on t.2.1 (hcont_left.intervalIntegrable 0 (t : ℝ))
        (hcont_right.intervalIntegrable 0 (t : ℝ)) (fun s _ => ?_)
      let cs := c s
      let Lcs := fderiv ℝ (fun z => v z cs) (X x cs)
      have hsplit : v (X (x + h) cs) cs - v (X x cs) cs - Lcs (Y x cs h) =
          (v (X (x + h) cs) cs - v (X x cs) cs - Lcs (Δ cs)) + Lcs (R cs) := by
        have hsum : Δ cs = R cs + Y x cs h := by dsimp [Δ, R]; abel
        rw [hsum, map_add]
        abel
      rw [hsplit]
      have h1 : ‖v (X (x + h) cs) cs - v (X x cs) cs - Lcs (Δ cs)‖ ≤ ε' * C_G * ‖h‖ :=
        (hTaylor cs).trans (by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left (hΔ_gronwall cs) hε'.le)
      have h2 : ‖Lcs (R cs)‖ ≤ (K : ℝ) * ‖R cs‖ :=
        (ContinuousLinearMap.le_opNorm Lcs (R cs)).trans
          (mul_le_mul_of_nonneg_right (norm_fderiv_v_le hLip hcd cs (X x cs)) (norm_nonneg _))
      exact (norm_add_le _ _).trans (add_le_add h1 h2)
    have hint_eval : ∫ s in (0 : ℝ)..(t : ℝ), (ε' * C_G * ‖h‖ + (K : ℝ) * ‖R (c s)‖) =
        (t : ℝ) * (ε' * C_G * ‖h‖) + (K : ℝ) * ∫ s in (0 : ℝ)..(t : ℝ), ‖R (c s)‖ := by
      have hadd := intervalIntegral.integral_add (f := fun _ : ℝ => ε' * C_G * ‖h‖)
        (g := fun s : ℝ => (K : ℝ) * ‖R (c s)‖)
        (continuous_const.intervalIntegrable (μ := MeasureTheory.volume) 0 (t : ℝ))
        ((continuous_const.mul (hR_cont.comp hc_cont).norm).intervalIntegrable
          (μ := MeasureTheory.volume) 0 (t : ℝ))
      rw [hadd, intervalIntegral.integral_const, sub_zero, smul_eq_mul,
        intervalIntegral.integral_const_mul]
    have ht_le : (t : ℝ) * (ε' * C_G * ‖h‖) ≤ τ * ε' * C_G * ‖h‖ := by
      have hnonneg : 0 ≤ ε' * C_G * ‖h‖ := mul_nonneg (mul_nonneg hε'.le hC_G_pos.le) (norm_nonneg h)
      calc (t : ℝ) * (ε' * C_G * ‖h‖) ≤ τ * (ε' * C_G * ‖h‖) :=
            mul_le_mul_of_nonneg_right t.2.2 hnonneg
        _ = τ * ε' * C_G * ‖h‖ := by ring
    linarith [hint_norm, hint_mono, hint_eval]
  have hR_gronwall : ∀ t : Icc (0 : ℝ) τ, ‖R t‖ ≤ C_G * (τ * ε' * C_G * ‖h‖) :=
    gronwall_integral hτ (by positivity) hK hR_cont hR_bound
  refine (ContinuousMap.norm_le _ (mul_nonneg hε.le (norm_nonneg h))).mpr (fun t => ?_)
  have hfinal_const : C_G * (τ * ε' * C_G) ≤ ε := by
    have hden : 0 < C_G * τ * C_G + 1 := by positivity
    calc C_G * (τ * ε' * C_G) = (C_G * τ * C_G) * (ε / (C_G * τ * C_G + 1)) := by
          dsimp [ε']; ring
      _ ≤ (C_G * τ * C_G + 1) * (ε / (C_G * τ * C_G + 1)) := by
          gcongr; linarith
      _ = ε := by field_simp [hden.ne']
  calc ‖(X (x + h) - X x - D h) t‖ = ‖R t‖ := rfl
    _ ≤ C_G * (τ * ε' * C_G * ‖h‖) := hR_gronwall t
    _ = (C_G * (τ * ε' * C_G)) * ‖h‖ := by ring
    _ ≤ ε * ‖h‖ := mul_le_mul_of_nonneg_right hfinal_const (norm_nonneg h)
