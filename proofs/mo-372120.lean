import OMAStatements.S_mo_372120

open Filter Set
open scoped Topology
open OMA.S_mo_372120

namespace OMA.P_mo_372120

private noncomputable def pt (j : ℕ) : Interval :=
  ⟨((j : ℝ) + 2)⁻¹, by positivity, inv_le_one_of_one_le₀ (by linarith)⟩

private def zeroPt : Interval :=
  ⟨0, by norm_num, by norm_num⟩

private lemma tendsto_pt : Tendsto pt atTop (𝓝 zeroPt) := by
  rw [tendsto_subtype_rng]
  change Tendsto (fun j : ℕ => ((j : ℝ) + 2)⁻¹) atTop (𝓝 0)
  exact tendsto_inv_atTop_zero.comp
    (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)

private noncomputable def evalPt (j : ℕ) : Dual :=
  ContinuousMap.evalCLM ℝ (pt j)

private noncomputable def evalZero : Dual :=
  ContinuousMap.evalCLM ℝ zeroPt

private lemma tendsto_evalPt (f : CInterval) :
    Tendsto (fun j => evalPt j f) atTop (𝓝 (evalZero f)) :=
  (f.continuous.tendsto zeroPt).comp tendsto_pt

private noncomputable def trap (p q r s x : ℝ) : ℝ :=
  max 0 (min 1 (min ((x - p) / (q - p)) ((s - x) / (s - r))))

private lemma trap_nonneg (p q r s x : ℝ) : 0 ≤ trap p q r s x :=
  le_max_left _ _

private lemma trap_le_one (p q r s x : ℝ) : trap p q r s x ≤ 1 :=
  max_le (by norm_num) (min_le_left _ _)

private lemma trap_eq_zero_of_le_left {p q r s x : ℝ} (hpq : p < q) (hx : x ≤ p) :
    trap p q r s x = 0 := by
  have h1 : (x - p) / (q - p) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  exact max_eq_left (le_trans (min_le_right _ _) (le_trans (min_le_left _ _) h1))

private lemma trap_eq_zero_of_right_le {p q r s x : ℝ} (hrs : r < s) (hx : s ≤ x) :
    trap p q r s x = 0 := by
  have h1 : (s - x) / (s - r) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  exact max_eq_left (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) h1))

private lemma trap_eq_one_of_mem {p q r s x : ℝ} (hpq : p < q) (hrs : r < s)
    (hxq : q ≤ x) (hxr : x ≤ r) : trap p q r s x = 1 := by
  have h1 : 1 ≤ (x - p) / (q - p) := (one_le_div (by linarith)).2 (by linarith)
  have h2 : 1 ≤ (s - x) / (s - r) := (one_le_div (by linarith)).2 (by linarith)
  have hmin : min 1 (min ((x - p) / (q - p)) ((s - x) / (s - r))) = 1 :=
    min_eq_left (le_min h1 h2)
  rw [trap, hmin]
  norm_num

private noncomputable def pEnd (cut : ℕ → ℕ) (n : ℕ) : ℝ :=
  ((cut (n + 1) : ℝ) + 4 / 3)⁻¹

private noncomputable def qEnd (cut : ℕ → ℕ) (n : ℕ) : ℝ :=
  ((cut (n + 1) : ℝ) + 1)⁻¹

private noncomputable def rEnd (cut : ℕ → ℕ) (n : ℕ) : ℝ :=
  ((cut n : ℝ) + 2)⁻¹

private noncomputable def sEnd (cut : ℕ → ℕ) (n : ℕ) : ℝ :=
  ((cut n : ℝ) + 5 / 3)⁻¹

private noncomputable def bump (cut : ℕ → ℕ) (n : ℕ) : CInterval :=
  ⟨fun x => trap (pEnd cut n) (qEnd cut n) (rEnd cut n) (sEnd cut n) x.1, by
    unfold trap
    fun_prop⟩

private lemma pEnd_pos (cut : ℕ → ℕ) (n : ℕ) : 0 < pEnd cut n := by
  unfold pEnd
  positivity

private lemma pEnd_lt_qEnd (cut : ℕ → ℕ) (n : ℕ) : pEnd cut n < qEnd cut n := by
  unfold pEnd qEnd
  exact inv_strictAnti₀ (by positivity) (by linarith)

private lemma rEnd_lt_sEnd (cut : ℕ → ℕ) (n : ℕ) : rEnd cut n < sEnd cut n := by
  unfold rEnd sEnd
  exact inv_strictAnti₀ (by positivity) (by linarith)

private lemma sEnd_lt_pEnd_of_lt {cut : ℕ → ℕ} (hcut : StrictMono cut) {n m : ℕ} (hnm : n < m) :
    sEnd cut m < pEnd cut n := by
  unfold sEnd pEnd
  have hle : (cut (n + 1) : ℝ) ≤ (cut m : ℝ) := by
    exact_mod_cast hcut.monotone (Nat.succ_le_of_lt hnm)
  exact inv_strictAnti₀ (by positivity) (by linarith)

private lemma bump_zeroPt (cut : ℕ → ℕ) (n : ℕ) : bump cut n zeroPt = 0 :=
  trap_eq_zero_of_le_left (pEnd_lt_qEnd cut n) (le_of_lt (pEnd_pos cut n))

private lemma bump_pt_eq_one {cut : ℕ → ℕ} {n j : ℕ}
    (hj : j ∈ Finset.Ico (cut n) (cut (n + 1))) : bump cut n (pt j) = 1 := by
  rw [Finset.mem_Ico] at hj
  refine trap_eq_one_of_mem (pEnd_lt_qEnd cut n) (rEnd_lt_sEnd cut n) ?_ ?_
  · unfold qEnd pt
    have h1 : (j : ℝ) + 2 ≤ (cut (n + 1) : ℝ) + 1 := by
      exact_mod_cast (show j + 2 ≤ cut (n + 1) + 1 by omega)
    exact inv_anti₀ (by positivity) h1
  · unfold rEnd pt
    have h2 : (cut n : ℝ) + 2 ≤ (j : ℝ) + 2 := by
      exact_mod_cast (show cut n + 2 ≤ j + 2 by omega)
    exact inv_anti₀ (by positivity) h2

private lemma bump_disjoint {cut : ℕ → ℕ} (hcut : StrictMono cut) {n m : ℕ}
    (hnm : n ≠ m) (x : Interval) : bump cut n x = 0 ∨ bump cut m x = 0 := by
  rcases lt_or_gt_of_ne hnm with hlt | hgt
  · have hsp : sEnd cut m < pEnd cut n := sEnd_lt_pEnd_of_lt hcut hlt
    rcases le_total x.1 (pEnd cut n) with hx | hx
    · exact Or.inl (trap_eq_zero_of_le_left (pEnd_lt_qEnd cut n) hx)
    · exact Or.inr (trap_eq_zero_of_right_le (rEnd_lt_sEnd cut m) (le_trans (le_of_lt hsp) hx))
  · have hsp : sEnd cut n < pEnd cut m := sEnd_lt_pEnd_of_lt hcut hgt
    rcases le_total x.1 (pEnd cut m) with hx | hx
    · exact Or.inr (trap_eq_zero_of_le_left (pEnd_lt_qEnd cut m) hx)
    · exact Or.inl (trap_eq_zero_of_right_le (rEnd_lt_sEnd cut n) (le_trans (le_of_lt hsp) hx))

private lemma norm_sum_smul_bump_le_one {cut : ℕ → ℕ} (hcut : StrictMono cut)
    (F : Finset ℕ) (σ : ℕ → ℝ) (hσ : ∀ n, |σ n| ≤ 1) :
    ‖∑ n ∈ F, σ n • bump cut n‖ ≤ 1 := by
  rw [ContinuousMap.norm_le _ (by norm_num : (0 : ℝ) ≤ 1)]
  intro x
  rw [Real.norm_eq_abs, ContinuousMap.coe_sum, Finset.sum_apply]
  simp only [ContinuousMap.coe_smul, Pi.smul_apply, smul_eq_mul]
  by_cases h : ∃ k ∈ F, bump cut k x ≠ 0
  · rcases h with ⟨k, hkF, hkx⟩
    have hsum : ∑ n ∈ F, σ n * bump cut n x = σ k * bump cut k x := by
      refine Finset.sum_eq_single k ?_ ?_
      · intro n _ hnk
        rcases bump_disjoint hcut hnk x with hn0 | hk0
        · simp [hn0]
        · exact absurd hk0 hkx
      · intro hk
        exact absurd hkF hk
    rw [hsum, abs_mul]
    have hb : |bump cut k x| ≤ 1 := by
      dsimp only [bump, ContinuousMap.coe_mk]
      rw [abs_of_nonneg (trap_nonneg _ _ _ _ _)]
      exact trap_le_one _ _ _ _ _
    nlinarith [hσ k, abs_nonneg (σ k), abs_nonneg (bump cut k x)]
  · push Not at h
    have hsum : ∑ n ∈ F, σ n * bump cut n x = 0 :=
      Finset.sum_eq_zero fun n hn => by simp [h n hn]
    rw [hsum, abs_zero]
    norm_num

private lemma tendsto_dual_bump {cut : ℕ → ℕ} (hcut : StrictMono cut) (φ : Dual) :
    Tendsto (fun n => φ (bump cut n)) atTop (𝓝 0) := by
  have hbound : ∀ F : Finset ℕ, ∑ n ∈ F, |φ (bump cut n)| ≤ ‖φ‖ := by
    intro F
    let σ : ℕ → ℝ := fun n => if 0 ≤ φ (bump cut n) then 1 else -1
    have hσ : ∀ n, |σ n| ≤ 1 := fun n => by
      dsimp only [σ]
      split_ifs <;> norm_num
    have hterm : ∀ n, |φ (bump cut n)| = σ n * φ (bump cut n) := fun n => by
      dsimp only [σ]
      split_ifs with h
      · rw [abs_of_nonneg h, one_mul]
      · rw [abs_of_neg (lt_of_not_ge h)]
        ring
    calc
      ∑ n ∈ F, |φ (bump cut n)| = ∑ n ∈ F, σ n * φ (bump cut n) := by
        refine Finset.sum_congr rfl fun n _ => hterm n
      _ = φ (∑ n ∈ F, σ n • bump cut n) := by
        rw [map_sum]
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [map_smul, smul_eq_mul]
      _ ≤ |φ (∑ n ∈ F, σ n • bump cut n)| := le_abs_self _
      _ = ‖φ (∑ n ∈ F, σ n • bump cut n)‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖φ‖ * ‖∑ n ∈ F, σ n • bump cut n‖ := φ.le_opNorm _
      _ ≤ ‖φ‖ * 1 := mul_le_mul_of_nonneg_left (norm_sum_smul_bump_le_one hcut F σ hσ) (norm_nonneg φ)
      _ = ‖φ‖ := mul_one _
  have hsumm : Summable (fun n => |φ (bump cut n)|) :=
    summable_of_sum_le (fun _ => abs_nonneg _) hbound
  exact tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa [Real.norm_eq_abs] using hsumm.tendsto_atTop_zero)

private lemma tendsto_weak_bump {cut : ℕ → ℕ} (hcut : StrictMono cut) :
    Tendsto (fun n => toWeakSpace ℝ CInterval (bump cut n))
      atTop (𝓝 (toWeakSpace ℝ CInterval 0)) := by
  have hinj : Function.Injective (topDualPairing ℝ CInterval).flip := by
    intro f g hfg
    ext x
    have hx := LinearMap.congr_fun hfg (ContinuousMap.evalCLM ℝ x)
    simpa [topDualPairing] using hx
  exact (WeakBilin.tendsto_iff_forall_eval_tendsto (topDualPairing ℝ CInterval).flip hinj).mpr fun φ => by
    change Tendsto (fun n => φ (bump cut n)) atTop (𝓝 (φ 0))
    rw [map_zero]
    exact tendsto_dual_bump hcut φ

private lemma convex_block_tendsto {cut : ℕ → ℕ} {weight : ℕ → ℕ → ℝ}
    (hcut : StrictMono cut)
    (hw0 : ∀ n, ∀ j ∈ Finset.Ico (cut n) (cut (n + 1)), 0 ≤ weight n j)
    (hw1 : ∀ n, ∑ j ∈ Finset.Ico (cut n) (cut (n + 1)), weight n j = 1)
    (f : CInterval) :
    Tendsto (fun n => ∑ j ∈ Finset.Ico (cut n) (cut (n + 1)), weight n j * evalPt j f)
      atTop (𝓝 (evalZero f)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (tendsto_evalPt f) (ε / 2) (half_pos hε)
  refine ⟨N, fun n hn => ?_⟩
  rw [Real.dist_eq]
  have hsub :
      (∑ j ∈ Finset.Ico (cut n) (cut (n + 1)), weight n j * evalPt j f) - evalZero f =
      ∑ j ∈ Finset.Ico (cut n) (cut (n + 1)), weight n j * (evalPt j f - evalZero f) := by
    have hmul : evalZero f =
        ∑ j ∈ Finset.Ico (cut n) (cut (n + 1)), weight n j * evalZero f := by
      rw [← Finset.sum_mul, hw1 n, one_mul]
    conv_lhs => rw [hmul]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [hsub]
  calc
    |∑ j ∈ Finset.Ico (cut n) (cut (n + 1)), weight n j * (evalPt j f - evalZero f)|
        ≤ ∑ j ∈ Finset.Ico (cut n) (cut (n + 1)), |weight n j * (evalPt j f - evalZero f)| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ Finset.Ico (cut n) (cut (n + 1)), weight n j * (ε / 2) := by
          refine Finset.sum_le_sum fun j hj => ?_
          rw [abs_mul, abs_of_nonneg (hw0 n j hj)]
          have hjN : N ≤ j := le_trans hn (le_trans (hcut.id_le n) (Finset.mem_Ico.mp hj).1)
          have hdist : |evalPt j f - evalZero f| < ε / 2 := by
            simpa [Real.dist_eq] using hN j hjN
          exact mul_le_mul_of_nonneg_left (le_of_lt hdist) (hw0 n j hj)
    _ = ε / 2 := by rw [← Finset.sum_mul, hw1 n, one_mul]
    _ < ε := half_lt_self hε

end OMA.P_mo_372120

theorem OMA.solution : type_of% @OMA.S_mo_372120.main := by
  intro hK
  obtain ⟨cut, weight, v, hcut, hw0, hw1, hconv⟩ :=
    hK OMA.P_mo_372120.evalPt OMA.P_mo_372120.evalZero OMA.P_mo_372120.tendsto_evalPt
  have hv : ∀ f : CInterval, v f = OMA.P_mo_372120.evalZero f := by
    intro f
    have hsing : IsCompact (toWeakSpace ℝ CInterval '' ({f} : Set CInterval)) := by
      rw [Set.image_singleton]
      exact isCompact_singleton
    have h1 : Tendsto
        (fun n => ∑ j ∈ Finset.Ico (cut n) (cut (n + 1)),
          weight n j * OMA.P_mo_372120.evalPt j f)
        atTop (𝓝 (v f)) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hconv {f} hsing ε hε)
      exact ⟨N, fun n hn => by simpa [Real.dist_eq] using hN n hn f rfl⟩
    exact tendsto_nhds_unique h1 (OMA.P_mo_372120.convex_block_tendsto hcut hw0 hw1 f)
  let K : Set CInterval := insert 0 (Set.range (OMA.P_mo_372120.bump cut))
  have hK_cpt : IsCompact (toWeakSpace ℝ CInterval '' K) := by
    have himg : toWeakSpace ℝ CInterval '' K =
        insert (toWeakSpace ℝ CInterval 0)
          (Set.range (fun n => toWeakSpace ℝ CInterval (OMA.P_mo_372120.bump cut n))) := by
      dsimp only [K]
      rw [Set.image_insert_eq, ← Set.range_comp]
      rfl
    rw [himg]
    exact (OMA.P_mo_372120.tendsto_weak_bump hcut).isCompact_insert_range
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hconv K hK_cpt (1 / 2) (by norm_num))
  have hbad := hN N le_rfl (OMA.P_mo_372120.bump cut N) (Or.inr ⟨N, rfl⟩)
  have hsum_one :
      ∑ j ∈ Finset.Ico (cut N) (cut (N + 1)),
        weight N j * OMA.P_mo_372120.evalPt j (OMA.P_mo_372120.bump cut N) = 1 := by
    calc
      ∑ j ∈ Finset.Ico (cut N) (cut (N + 1)),
          weight N j * OMA.P_mo_372120.evalPt j (OMA.P_mo_372120.bump cut N)
          = ∑ j ∈ Finset.Ico (cut N) (cut (N + 1)), weight N j * 1 := by
            refine Finset.sum_congr rfl fun j hj => ?_
            rw [OMA.P_mo_372120.evalPt, ContinuousMap.evalCLM_apply,
              OMA.P_mo_372120.bump_pt_eq_one hj]
      _ = ∑ j ∈ Finset.Ico (cut N) (cut (N + 1)), weight N j := by simp
      _ = 1 := hw1 N
  have hv_zero : v (OMA.P_mo_372120.bump cut N) = 0 := by
    rw [hv, OMA.P_mo_372120.evalZero, ContinuousMap.evalCLM_apply, OMA.P_mo_372120.bump_zeroPt]
  rw [hsum_one, hv_zero] at hbad
  norm_num at hbad
