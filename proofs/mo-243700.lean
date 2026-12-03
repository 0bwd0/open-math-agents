import OMAStatements.S_mo_243700
import Mathlib

namespace Mo243700

open MeasureTheory Set

private lemma measureReal_Ioo_pos {L u v : ℝ} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hsupp : μ.support = Icc 0 L) (hu0 : 0 ≤ u) (huv : u < v) (hvL : v ≤ L) :
    0 < μ.real (Ioo u v) := by
  have hmid_mem : (u + v) / 2 ∈ Ioo u v := ⟨by linarith, by linarith⟩
  have hmid_supp : (u + v) / 2 ∈ μ.support := by
    rw [hsupp]
    exact ⟨by linarith, by linarith⟩
  have hpos : 0 < μ (Ioo u v) :=
    (Measure.mem_support_iff_forall _).mp hmid_supp (Ioo u v) (isOpen_Ioo.mem_nhds hmid_mem)
  exact ENNReal.toReal_pos hpos.ne' (measure_ne_top μ _)

private lemma ae_mem_Icc_of_support {L : ℝ} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hsupp : μ.support = Icc 0 L) : ∀ᵐ x ∂μ, x ∈ Icc 0 L := by
  rw [← hsupp]
  exact Measure.support_mem_ae

end Mo243700

open MeasureTheory Set Filter in
theorem OMA.solution : type_of% @OMA.S_mo_243700.main := by
  intro L bhat μ _ b φ hL hbhat0 hbhatL hsupp hconc hb0 hbL hble _ _ hinv hm_eq
  -- Step 1: b x = x on [0, L]
  have hb_eq : ∀ x ∈ Icc 0 L, b x = x := by
    intro x hx
    apply le_antisymm (hble x hx)
    set t : ℝ := x / L
    have ht0 : 0 ≤ t := div_nonneg hx.1 hL.le
    have ht1 : 0 ≤ 1 - t := sub_nonneg.mpr ((div_le_one hL).mpr hx.2)
    have hsum : (1 - t) + t = 1 := by ring
    have hcomb : (1 - t) • (0 : ℝ) + t • L = x := by
      simp [t, div_mul_cancel₀ x hL.ne']
    have hle := hconc.2 ⟨le_rfl, hL.le⟩ ⟨hL.le, le_rfl⟩ ht1 ht0 hsum
    rw [hcomb, hb0, hbL] at hle
    simpa [t, div_mul_cancel₀ x hL.ne'] using hle
  -- Step 2: φ x = x on [0, L]
  have hφ_eq : ∀ x ∈ Icc 0 L, φ x = x := by
    intro x hx
    have hfb : φ (b x) = x := hinv.2 hx
    rwa [hb_eq x hx] at hfb
  -- Step 3: Simplify m = φ bhat = bhat = ∫ y, y ∂μ and setup integrability
  have hbhat_mem : bhat ∈ Icc 0 L := ⟨hbhat0, hbhatL.le⟩
  have hφbhat : φ bhat = bhat := hφ_eq bhat hbhat_mem
  set m : ℝ := bhat
  have hm_int : ∫ y, y ∂μ = m := by rw [← hm_eq, hφbhat]
  have hμ_ae : ∀ᵐ y ∂μ, y ∈ Icc 0 L := Mo243700.ae_mem_Icc_of_support hsupp
  have hid_int : Integrable (fun y : ℝ => y) μ := by
    refine (integrable_const L).mono' aestronglyMeasurable_id ?_
    filter_upwards [hμ_ae] with y hy
    rw [Real.norm_eq_abs, abs_of_nonneg hy.1]
    exact hy.2
  have hsub_int : ∀ c : ℝ, Integrable (fun y : ℝ => y - c) μ :=
    fun c => hid_int.sub (integrable_const c)
  have hsub_int' : ∀ c : ℝ, Integrable (fun y : ℝ => c - y) μ :=
    fun c => (integrable_const c).sub hid_int
  have hmean_sub : ∀ c : ℝ, ∫ y, (y - c) ∂μ = m - c := by
    intro c
    rw [integral_sub hid_int (integrable_const c), hm_int, integral_const, probReal_univ, one_smul]
  -- Define g x = ∫ y in Ioi x, (y - x) ∂μ and establish its properties
  set g : ℝ → ℝ := fun x => ∫ y in Ioi x, (y - x) ∂μ
  have hg_nonneg : ∀ x : ℝ, 0 ≤ g x := fun x =>
    setIntegral_nonneg measurableSet_Ioi (fun y hy => sub_nonneg.mpr hy.le)
  have hg_anti : Antitone g := by
    intro x₁ x₂ hx
    have h1 : ∫ y in Ioi x₂, (y - x₂) ∂μ ≤ ∫ y in Ioi x₂, (y - x₁) ∂μ := by
      refine setIntegral_mono_on (hsub_int x₂).integrableOn (hsub_int x₁).integrableOn
        measurableSet_Ioi ?_
      intro y _
      linarith
    have h2 : ∫ y in Ioi x₂, (y - x₁) ∂μ ≤ ∫ y in Ioi x₁, (y - x₁) ∂μ := by
      refine setIntegral_mono_set (hsub_int x₁).integrableOn ?_
        (Eventually.of_forall (Ioi_subset_Ioi hx))
      exact ae_restrict_of_forall_mem measurableSet_Ioi (fun y hy => sub_nonneg.mpr hy.le)
    exact h1.trans h2
  have hg_int : Integrable g μ := by
    refine (integrable_const (g 0)).mono' hg_anti.measurable.aestronglyMeasurable ?_
    filter_upwards [hμ_ae] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (hg_nonneg x)]
    exact hg_anti hx.1
  -- Rewrite payoff μ b m s explicitly
  have hpayoff_eq : ∀ s : ℝ,
      OMA.S_mo_243700.payoff μ b m s =
        (∫ x in Iic s, ((m - x) + g x) ∂μ) +
        μ.real (Ioc s m) * (∫ x in Ioc s m, (m - x) ∂μ) := by
    intro s
    unfold OMA.S_mo_243700.payoff
    congr 1
    · refine setIntegral_congr_ae measurableSet_Iic ?_
      filter_upwards [hμ_ae] with x hx _
      have hbx : b x = x := hb_eq x hx
      have hpt : ∀ y : ℝ, (if x < y then 2 * y - b x - x else y - b x) =
          (y - x) + (Ioi x).indicator (fun y => y - x) y := by
        intro y
        rw [hbx]
        by_cases hxy : x < y
        · simp [hxy]; ring
        · simp [hxy]
      simp_rw [hpt]
      rw [integral_add (hsub_int x) ((hsub_int x).indicator measurableSet_Ioi),
        hmean_sub x, integral_indicator measurableSet_Ioi]
    · simp_rw [hmean_sub]
      rw [setIntegral_const, smul_eq_mul]
  -- Prove StrictMonoOn
  intro z₁ hz₁ z₂ hz₂ hlt
  have hz₁_mem : z₁ ∈ Icc 0 L := ⟨hz₁.1, hz₁.2.trans hbhatL.le⟩
  have hz₂_mem : z₂ ∈ Icc 0 L := ⟨hz₂.1, hz₂.2.trans hbhatL.le⟩
  change OMA.S_mo_243700.payoff μ b (φ bhat) (φ z₁) <
    OMA.S_mo_243700.payoff μ b (φ bhat) (φ z₂)
  rw [hφbhat, hφ_eq z₁ hz₁_mem, hφ_eq z₂ hz₂_mem]
  set s₁ : ℝ := z₁
  set s₂ : ℝ := z₂
  have hs₁0 : 0 ≤ s₁ := hz₁.1
  have hs₁₂ : s₁ < s₂ := hlt
  have hs₂m : s₂ ≤ m := hz₂.2
  -- Define A = Ioc s₁ s₂ and B = Ioc s₂ m
  set A : Set ℝ := Ioc s₁ s₂
  set B : Set ℝ := Ioc s₂ m
  set I_A : ℝ := ∫ x in A, (m - x) ∂μ
  set I_B : ℝ := ∫ x in B, (m - x) ∂μ
  set G_A : ℝ := ∫ x in A, g x ∂μ
  set p_A : ℝ := μ.real A
  set p_B : ℝ := μ.real B
  -- Decompose integrals and measures
  have hIic_split : ∫ x in Iic s₂, ((m - x) + g x) ∂μ =
      (∫ x in Iic s₁, ((m - x) + g x) ∂μ) + (I_A + G_A) := by
    have hunion : Iic s₁ ∪ A = Iic s₂ := Iic_union_Ioc_eq_Iic hs₁₂.le
    have hfg : Integrable (fun x => (m - x) + g x) μ := (hsub_int' m).add hg_int
    rw [← hunion,
      setIntegral_union (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc hfg.integrableOn hfg.integrableOn]
    congr 1
    exact integral_add (hsub_int' m).integrableOn hg_int.integrableOn
  have hIoc_union : A ∪ B = Ioc s₁ m := Ioc_union_Ioc_eq_Ioc hs₁₂.le hs₂m
  have hAB_disj : Disjoint A B :=
    Set.disjoint_left.mpr (fun _ hx₁ hx₂ => not_lt.mpr hx₁.2 hx₂.1)
  have hp_split : μ.real (Ioc s₁ m) = p_A + p_B := by
    rw [← hIoc_union, measureReal_union hAB_disj measurableSet_Ioc]
  have hI_split : ∫ x in Ioc s₁ m, (m - x) ∂μ = I_A + I_B := by
    rw [← hIoc_union,
      setIntegral_union hAB_disj measurableSet_Ioc
        (hsub_int' m).integrableOn (hsub_int' m).integrableOn]
  -- Exact difference formula
  have hdiff : OMA.S_mo_243700.payoff μ b m s₂ - OMA.S_mo_243700.payoff μ b m s₁ =
      (1 - (p_A + p_B)) * I_A + G_A - p_A * I_B := by
    rw [hpayoff_eq s₂, hpayoff_eq s₁, hIic_split, hp_split, hI_split]
    ring
  -- Key identity: ∫_{Ioi m} (y - m) = ∫_{Iic m} (m - y) ≥ I_B
  have htail_eq : ∫ y in Ioi m, (y - m) ∂μ = ∫ y in Iic m, (m - y) ∂μ := by
    have h0 : ∫ y in (Iic m ∪ Ioi m), (y - m) ∂μ = 0 := by
      rw [Iic_union_Ioi, setIntegral_univ, hmean_sub m, sub_self]
    rw [setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
      (hsub_int m).integrableOn (hsub_int m).integrableOn] at h0
    have hneg : ∫ y in Iic m, (m - y) ∂μ = -(∫ y in Iic m, (y - m) ∂μ) := by
      rw [← integral_neg]
      congr 1; ext y; ring
    linarith
  have hIB_le_tail : I_B ≤ ∫ y in Ioi m, (y - m) ∂μ := by
    rw [htail_eq]
    refine setIntegral_mono_set (hsub_int' m).integrableOn ?_
      (Eventually.of_forall Ioc_subset_Iic_self)
    exact ae_restrict_of_forall_mem measurableSet_Iic (fun y hy => sub_nonneg.mpr hy)
  -- Pointwise lower bound on g x for x ∈ A
  have hg_lower : ∀ x ∈ A, I_B + μ.real (Ioi m) * (m - x) ≤ g x := by
    intro x hx
    have hxm : x ≤ m := hx.2.trans hs₂m
    have hmono : ∫ y in Ioi m, (y - x) ∂μ ≤ g x := by
      refine setIntegral_mono_set (hsub_int x).integrableOn ?_
        (Eventually.of_forall (Ioi_subset_Ioi hxm))
      exact ae_restrict_of_forall_mem measurableSet_Ioi (fun y hy => sub_nonneg.mpr hy.le)
    have hsplit : ∫ y in Ioi m, (y - x) ∂μ =
        (∫ y in Ioi m, (y - m) ∂μ) + μ.real (Ioi m) * (m - x) := by
      have hpt : (fun y : ℝ => y - x) = fun y => (y - m) + (m - x) := by
        ext y; ring
      rw [hpt, integral_add (hsub_int m).integrableOn integrableOn_const,
        setIntegral_const, smul_eq_mul]
    linarith
  -- Integrate lower bound over A
  have hGA_lower : p_A * I_B + μ.real (Ioi m) * I_A ≤ G_A := by
    have hlhs : ∫ x in A, (I_B + μ.real (Ioi m) * (m - x)) ∂μ =
        p_A * I_B + μ.real (Ioi m) * I_A := by
      rw [integral_add (integrable_const I_B).integrableOn
        ((hsub_int' m).const_mul (μ.real (Ioi m))).integrableOn,
        setIntegral_const, smul_eq_mul, integral_const_mul]
    rw [← hlhs]
    refine setIntegral_mono_on
      ((integrable_const I_B).add ((hsub_int' m).const_mul (μ.real (Ioi m)))).integrableOn
      hg_int.integrableOn measurableSet_Ioc hg_lower
  -- Nonnegativity of (1 - (p_A + p_B)) * I_A
  have hp_le_one : p_A + p_B ≤ 1 := by
    rw [← hp_split, ← probReal_univ (μ := μ)]
    exact measureReal_mono (subset_univ _)
  have hIA_nonneg : 0 ≤ I_A :=
    setIntegral_nonneg measurableSet_Ioc (fun x hx => sub_nonneg.mpr (hx.2.trans hs₂m))
  have hfirst_nonneg : 0 ≤ (1 - (p_A + p_B)) * I_A :=
    mul_nonneg (sub_nonneg.mpr hp_le_one) hIA_nonneg
  -- Strict positivity of μ.real (Ioi m)
  have htail_pos : 0 < μ.real (Ioi m) := by
    have hIoo_pos : 0 < μ.real (Ioo m L) :=
      Mo243700.measureReal_Ioo_pos hsupp hbhat0 hbhatL le_rfl
    exact lt_of_lt_of_le hIoo_pos (measureReal_mono (fun y hy => hy.1))
  -- Strict positivity of I_A
  have hIA_pos : 0 < I_A := by
    set c : ℝ := (s₁ + s₂) / 2 with hc
    have hs₁c : s₁ < c := by linarith
    have hcs₂ : c < s₂ := by linarith
    have hC_sub_A : Ioo s₁ c ⊆ A := fun x hx => ⟨hx.1, hx.2.le.trans hcs₂.le⟩
    have hC_pos : 0 < μ.real (Ioo s₁ c) :=
      Mo243700.measureReal_Ioo_pos hsupp hs₁0 hs₁c (hcs₂.le.trans (hs₂m.trans hbhatL.le))
    have hstep1 : μ.real (Ioo s₁ c) * ((s₂ - s₁) / 2) ≤ ∫ x in Ioo s₁ c, (m - x) ∂μ := by
      have hconst : ∫ _x in Ioo s₁ c, ((s₂ - s₁) / 2) ∂μ = μ.real (Ioo s₁ c) * ((s₂ - s₁) / 2) := by
        rw [setIntegral_const, smul_eq_mul]
      rw [← hconst]
      refine setIntegral_mono_on integrableOn_const (hsub_int' m).integrableOn measurableSet_Ioo ?_
      intro x hx
      have : x < c := hx.2
      linarith
    have hstep2 : ∫ x in Ioo s₁ c, (m - x) ∂μ ≤ I_A := by
      refine setIntegral_mono_set (hsub_int' m).integrableOn ?_ (Eventually.of_forall hC_sub_A)
      exact ae_restrict_of_forall_mem measurableSet_Ioc (fun x hx => sub_nonneg.mpr (hx.2.trans hs₂m))
    have hprod_pos : 0 < μ.real (Ioo s₁ c) * ((s₂ - s₁) / 2) :=
      mul_pos hC_pos (by linarith)
    linarith
  have hfinal_pos : 0 < μ.real (Ioi m) * I_A := mul_pos htail_pos hIA_pos
  linarith
