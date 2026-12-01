import OMAStatements.S_mo_31934

open Set Metric

private lemma journey_false_of_ne {S : Set ℂ} {v : ℂ → ℂ}
    (hdiff : Differentiable ℝ v) (hv : ∀ p ∈ S, v p = 0)
    {p q : ℂ} (hp : p ∈ S) (hpq : p ≠ q)
    (hj : OMA.S_mo_31934.Journey S v p q) : False := by
  obtain ⟨T, γ, hT, hγ0, hγT, hcont, hderiv, _⟩ := hj
  have hL : HasFDerivAt v (fderiv ℝ v p) p := (hdiff p).hasFDerivAt
  obtain ⟨δ, hδ, hδ_bound⟩ := Metric.mem_nhds_iff.mp
    ((hL.isLittleO.bound (by norm_num : (0 : ℝ) < 1)))
  let K : ℝ := 1 + ‖fderiv ℝ v p‖
  have hK : 0 < K := by positivity
  have hbound : ∀ z : ℂ, dist z p < δ → ‖v z‖ ≤ K * ‖z - p‖ := by
    intro z hz
    have h1 : ‖v z - v p - fderiv ℝ v p (z - p)‖ ≤ 1 * ‖z - p‖ := hδ_bound hz
    rw [hv p hp, sub_zero, one_mul] at h1
    calc ‖v z‖ = ‖(v z - fderiv ℝ v p (z - p)) + fderiv ℝ v p (z - p)‖ := by ring_nf
      _ ≤ ‖v z - fderiv ℝ v p (z - p)‖ + ‖fderiv ℝ v p (z - p)‖ := norm_add_le _ _
      _ ≤ ‖z - p‖ + ‖fderiv ℝ v p‖ * ‖z - p‖ :=
          add_le_add h1 (ContinuousLinearMap.le_opNorm _ _)
      _ = K * ‖z - p‖ := by ring
  have hclosed : IsClosed {t ∈ Icc 0 T | γ t = p} := by
    have h1 : {t ∈ Icc 0 T | γ t = p} = Icc 0 T ∩ (γ ⁻¹' {p}) := by ext t; simp
    rw [h1]
    exact hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
  let A : Set ℝ := {t ∈ Icc 0 T | γ t = p}
  have hA_ne : A.Nonempty := ⟨0, ⟨le_rfl, hT.le⟩, hγ0⟩
  have hA_bdd : BddAbove A := ⟨T, fun _ ht => ht.1.2⟩
  let t0 : ℝ := sSup A
  have ht0_mem : t0 ∈ A := hclosed.csSup_mem hA_ne hA_bdd
  have ht0_lt : t0 < T := by
    rcases eq_or_lt_of_le ht0_mem.1.2 with h | h
    · exfalso
      have := ht0_mem.2
      rw [h, hγT] at this
      exact hpq this.symm
    · exact h
  have hcont_t0 : ContinuousWithinAt γ (Icc 0 T) t0 := hcont t0 ht0_mem.1
  rw [ContinuousWithinAt, Metric.tendsto_nhdsWithin_nhds] at hcont_t0
  obtain ⟨η, hη, hη_ball⟩ := hcont_t0 δ hδ
  let b : ℝ := min T (t0 + η / 2)
  have ht0_lt_b : t0 < b := lt_min ht0_lt (by linarith)
  have hb_le_T : b ≤ T := min_le_left _ _
  have h_eps : ∀ ε > 0, ‖γ b - p‖ ≤ ε * Real.exp ((K + 1) * (b - t0)) := by
    intro ε hε
    have hex_f' : ∀ t : ℝ, ∃ v' : ℂ, (v' = 0 ∨ v' = v (γ t)) ∧
        (t ∈ Ico t0 b → HasDerivWithinAt (fun s => γ s - p) v' (Ici t) t) := by
      intro t
      by_cases ht : t ∈ Ico t0 b
      · have ht_Ico : t ∈ Ico 0 T := ⟨le_trans ht0_mem.1.1 ht.1, lt_of_lt_of_le ht.2 hb_le_T⟩
        rcases hderiv t ht_Ico with hd0 | hdv
        · exact ⟨0, Or.inl rfl, fun _ => by simpa using hd0.sub_const p⟩
        · exact ⟨v (γ t), Or.inr rfl, fun _ => by simpa using hdv.sub_const p⟩
      · exact ⟨0, Or.inl rfl, fun h => absurd h ht⟩
    let f' : ℝ → ℂ := fun t => Classical.choose (hex_f' t)
    let B : ℝ → ℝ := fun t => ε * Real.exp ((K + 1) * (t - t0))
    let B' : ℝ → ℝ := fun t => (K + 1) * B t
    apply image_norm_le_of_norm_deriv_right_lt_deriv_boundary (E := ℂ) (f := fun t => γ t - p)
      (f' := f') (B := B) (B' := B')
    · exact (hcont.mono (Icc_subset_Icc ht0_mem.1.1 hb_le_T)).sub continuousOn_const
    · intro t ht
      exact (Classical.choose_spec (hex_f' t)).2 ht
    · simp [B, ht0_mem.2, hε.le]
    · intro x
      have hlin : HasDerivAt (fun t : ℝ => (K + 1) * (t - t0)) (K + 1) x := by
        simpa using ((hasDerivAt_id x).sub_const t0).const_mul (K + 1)
      have hexp := ((Real.hasDerivAt_exp ((K + 1) * (x - t0))).comp x hlin).const_mul ε
      have hB_eq : B' x = ε * (Real.exp ((K + 1) * (x - t0)) * (K + 1)) := by
        dsimp only [B', B]
        ring
      rw [hB_eq]
      exact hexp
    · intro t ht hnorm
      have ht_Icc : t ∈ Icc 0 T := ⟨le_trans ht0_mem.1.1 ht.1, le_trans ht.2.le hb_le_T⟩
      have hdist_γ : dist (γ t) p < δ := by
        rw [← ht0_mem.2]
        apply hη_ball ht_Icc
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)]
        linarith [ht.2, min_le_right T (t0 + η / 2)]
      have hf'_case := (Classical.choose_spec (hex_f' t)).1
      have hf'_le : ‖f' t‖ ≤ K * ‖γ t - p‖ := by
        dsimp only [f']
        rcases hf'_case with h0 | hv_eq
        · rw [h0, norm_zero]
          positivity
        · rw [hv_eq]
          exact hbound (γ t) hdist_γ
      have hB_pos : 0 < B t := by
        dsimp only [B]
        positivity
      rw [hnorm] at hf'_le
      dsimp only [B']
      linarith
    · exact ⟨ht0_lt_b.le, le_rfl⟩
  have hγb_norm : ‖γ b - p‖ ≤ 0 := by
    by_contra hpos
    push Not at hpos
    have hexp_pos : 0 < Real.exp ((K + 1) * (b - t0)) := Real.exp_pos _
    let ε := ‖γ b - p‖ / (2 * Real.exp ((K + 1) * (b - t0)))
    have hε : 0 < ε := by positivity
    have h1 := h_eps ε hε
    have h2 : ε * Real.exp ((K + 1) * (b - t0)) = ‖γ b - p‖ / 2 := by
      dsimp only [ε]
      field_simp
    linarith
  have hγb : γ b = p := by
    rw [norm_le_zero_iff, sub_eq_zero] at hγb_norm
    exact hγb_norm
  have hb_in_A : b ∈ A := ⟨⟨le_trans ht0_mem.1.1 ht0_lt_b.le, hb_le_T⟩, hγb⟩
  have := le_csSup hA_bdd hb_in_A
  linarith

theorem OMA.solution : type_of% @OMA.S_mo_31934.main := by
  intro A S
  constructor
  · rintro ⟨v, _, _, hdiff, hv, hacc, hjour⟩
    refine ⟨?_, ?_⟩
    · exact le_trans (norm_nonneg _) (hacc 0)
    · intro p hp q hq
      by_contra hpq
      exact journey_false_of_ne hdiff hv hp hpq (hjour p hp q hq hpq)
  · rintro ⟨hA, hsub⟩
    refine ⟨fun _ => 0, hsub.countable, hsub.pairwise _, differentiable_const 0,
      fun _ _ => rfl, ?_, fun p hp q hq hpq => absurd (hsub hp hq) hpq⟩
    intro z
    simp [hA]
