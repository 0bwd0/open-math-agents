import OMAStatements.S_arxiv_2402_15311
-- Credit: @Oceanswave

theorem OMA.solution : type_of% @OMA.S_arxiv_2402_15311.main := by
  intro V _ N a u v du dv ha hu hv hineq h0 t ht i₀
  by_contra hlt
  have hlt' : u t i₀ - v t i₀ < 0 := sub_neg.mpr (lt_of_not_ge hlt)
  let w : ℝ → V → ℝ := fun s i => u s i - v s i
  let dw : ℝ → V → ℝ := fun s i => du s i - dv s i
  have hw : ∀ s, 0 ≤ s → ∀ i, HasDerivWithinAt (fun r => w r i) (dw s i) (Set.Ici 0) s :=
    fun s hs i => (hu s hs i).sub (hv s hs i)
  let S : Set ℝ := {s : ℝ | 0 ≤ s ∧ ∃ i : V, w s i < 0}
  have hSne : S.Nonempty := ⟨t, ht, i₀, hlt'⟩
  have hSbdd : BddBelow S := ⟨0, fun _ hx => hx.1⟩
  let t₀ : ℝ := sInf S
  have ht₀0 : 0 ≤ t₀ := le_csInf hSne (fun _ hx => hx.1)
  have hbefore : ∀ s, 0 ≤ s → s < t₀ → ∀ i, 0 ≤ w s i := fun s hs hst i => by
    by_contra hneg
    exact not_le_of_gt hst (csInf_le hSbdd ⟨hs, i, lt_of_not_ge hneg⟩)
  have hat : ∀ i, 0 ≤ w t₀ i := by
    intro i
    rcases eq_or_lt_of_le ht₀0 with h0eq | ht₀pos
    · rw [← h0eq]; exact sub_nonneg.mpr (h0 i)
    · by_contra hneg
      have hwn : w t₀ i < 0 := lt_of_not_ge hneg
      rcases Metric.continuousWithinAt_iff.mp (hw t₀ ht₀0 i).continuousWithinAt (-w t₀ i)
          (by linarith) with ⟨δ, hδpos, hδ⟩
      let s := max 0 (t₀ - δ / 2)
      have hs0 : 0 ≤ s := le_max_left _ _
      have hs_ge : t₀ - δ / 2 ≤ s := le_max_right _ _
      have hst : s < t₀ := max_lt ht₀pos (by linarith)
      have hdist : dist s t₀ < δ := by
        rw [Real.dist_eq, abs_lt]
        exact ⟨by linarith, by linarith⟩
      have hws := hδ hs0 hdist
      rw [Real.dist_eq, abs_lt] at hws
      linarith [hbefore s hs0 hst i]
  have hright : ∀ i : V, ∃ δ : ℝ, 0 < δ ∧ ∀ s, t₀ ≤ s → s < t₀ + δ → 0 ≤ w s i := by
    intro i
    rcases eq_or_lt_of_le (hat i) with hw0 | hwpos
    · have hdwpos : 0 < dw t₀ i := by
        have hsum : 0 ≤ ∑ j ∈ N i, a t₀ i j * (w t₀ j - w t₀ i) :=
          Finset.sum_nonneg fun j hj => mul_nonneg (ha t₀ ht₀0 i j hj) (by linarith [hat j])
        have hdiff : ∑ j ∈ N i, a t₀ i j * (w t₀ j - w t₀ i) =
            (∑ j ∈ N i, a t₀ i j * (u t₀ j - u t₀ i)) -
              (∑ j ∈ N i, a t₀ i j * (v t₀ j - v t₀ i)) := by
          rw [← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun j _ => by dsimp only [w]; ring
        dsimp only [dw]
        linarith [hineq t₀ ht₀0 i]
      rcases Metric.tendsto_nhdsWithin_nhds.mp
          (hasDerivWithinAt_iff_tendsto_slope.mp (hw t₀ ht₀0 i)) (dw t₀ i) hdwpos with
        ⟨δ, hδpos, hδ⟩
      refine ⟨δ, hδpos, fun s hs1 hs2 => ?_⟩
      rcases eq_or_lt_of_le hs1 with rfl | hlt_s
      · exact hat i
      · have hmem : s ∈ Set.Ici (0 : ℝ) \ {t₀} := ⟨le_trans ht₀0 hlt_s.le, ne_of_gt hlt_s⟩
        have hdist : dist s t₀ < δ := by rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩
        have hsp := hδ hmem hdist
        rw [slope_def_field] at hsp
        rw [← hw0, sub_zero, Real.dist_eq, abs_lt] at hsp
        have hmul := (lt_div_iff₀ (sub_pos.mpr hlt_s)).mp (by linarith : 0 < w s i / (s - t₀))
        linarith
    · rcases Metric.continuousWithinAt_iff.mp (hw t₀ ht₀0 i).continuousWithinAt (w t₀ i) hwpos with
        ⟨δ, hδpos, hδ⟩
      refine ⟨δ, hδpos, fun s hs1 hs2 => ?_⟩
      have hdist : dist s t₀ < δ := by rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩
      have hws := hδ (by linarith : (0 : ℝ) ≤ s) hdist
      rw [Real.dist_eq, abs_lt] at hws
      linarith
  choose δf hδpos hδprop using hright
  let _ : Fintype V := Fintype.ofFinite V
  obtain ⟨j₀, _, hj₀⟩ := Finset.exists_min_image Finset.univ δf ⟨i₀, Finset.mem_univ i₀⟩
  have hlb : t₀ + δf j₀ ≤ t₀ := le_csInf hSne fun s hs => by
    by_contra hlt_s
    have hlt_s' : s < t₀ + δf j₀ := lt_of_not_ge hlt_s
    rcases hs with ⟨hs0, i, hneg⟩
    rcases lt_or_ge s t₀ with hlt1 | hge1
    · linarith [hbefore s hs0 hlt1 i]
    · have hle : δf j₀ ≤ δf i := hj₀ i (Finset.mem_univ i)
      linarith [hδprop i s hge1 (by linarith)]
  linarith [hδpos j₀]
