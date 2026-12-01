import OMAStatements.S_mo_331509
import Mathlib

open MeasureTheory

private lemma integrableOn_span {n k : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {gs : Fin k → (EuclideanSpace ℝ (Fin n) → ℝ)}
    (hgs : ∀ i, IntegrableOn (gs i) Ω volume)
    {h : EuclideanSpace ℝ (Fin n) → ℝ}
    (hh : h ∈ Submodule.span ℝ (Set.range gs)) :
    IntegrableOn h Ω volume := by
  induction hh using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨i, rfl⟩
    exact hgs i
  | zero => exact integrableOn_zero
  | add x y _ _ hx hy => exact hx.add hy
  | smul c x _ hx => exact hx.smul c

private lemma measurable_real_sign : Measurable Real.sign := by
  have h_eq : Real.sign = fun r : ℝ => if r < 0 then -1 else if 0 < r then 1 else 0 := by
    ext r
    rcases lt_trichotomy r 0 with hr | rfl | hr
    · simp [Real.sign_of_neg hr, hr]
    · simp [Real.sign_zero]
    · simp [Real.sign_of_pos hr, hr, not_lt_of_gt hr]
  rw [h_eq]
  exact Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const
    (Measurable.ite (measurableSet_lt measurable_const measurable_id) measurable_const
      measurable_const)

private lemma integrableOn_sign_mul {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {f g h : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : IntegrableOn f Ω volume) (hg : IntegrableOn g Ω volume)
    (hh : IntegrableOn h Ω volume) :
    IntegrableOn (fun x => Real.sign (f x - g x) * h x) Ω volume := by
  have hfg : AEStronglyMeasurable (fun x => f x - g x) (volume.restrict Ω) :=
    (hf.aestronglyMeasurable.sub hg.aestronglyMeasurable)
  have h_meas : AEStronglyMeasurable (fun x => Real.sign (f x - g x) * h x) (volume.restrict Ω) :=
    (measurable_real_sign.comp_aemeasurable hfg.aemeasurable).aestronglyMeasurable.mul
      hh.aestronglyMeasurable
  refine hh.norm.mono' h_meas (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
  have hsign : |Real.sign (f x - g x)| ≤ 1 := by
    rcases Real.sign_apply_eq (f x - g x) with h1 | h1 | h1 <;> rw [h1] <;> norm_num
  nlinarith [abs_nonneg (h x)]

private lemma integrableOn_ite_eq {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {f g u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : IntegrableOn f Ω volume) (hg : IntegrableOn g Ω volume)
    (hu : IntegrableOn u Ω volume) :
    IntegrableOn (fun x => if f x = g x then |u x| else 0) Ω volume := by
  let f' := hf.aestronglyMeasurable.mk f
  let g' := hg.aestronglyMeasurable.mk g
  let u' := hu.aestronglyMeasurable.mk u
  have hf'_meas : Measurable f' := hf.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hg'_meas : Measurable g' := hg.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hu'_meas : Measurable u' := hu.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have h_ae : (fun x => if f' x = g' x then |u' x| else 0) =ᵐ[volume.restrict Ω]
      (fun x => if f x = g x then |u x| else 0) := by
    filter_upwards [hf.aestronglyMeasurable.ae_eq_mk, hg.aestronglyMeasurable.ae_eq_mk,
      hu.aestronglyMeasurable.ae_eq_mk] with x hfx hgx hux
    dsimp only [f', g', u']
    split_ifs with h1 h2 h2
    · rw [hux]
    · exfalso; exact h2 (by rw [hfx, hgx, h1])
    · exfalso; exact h1 (by rw [← hfx, ← hgx, h2])
    · rfl
  have hZ'_meas : MeasurableSet {x | f' x = g' x} := by
    have : {x | f' x = g' x} = (fun x => f' x - g' x) ⁻¹' {0} := by
      ext x; simp [sub_eq_zero]
    rw [this]
    exact (hf'_meas.sub hg'_meas) (measurableSet_singleton 0)
  have h_meas : Measurable (fun x => if f' x = g' x then |u' x| else 0) :=
    Measurable.ite hZ'_meas hu'_meas.abs measurable_const
  refine hu.abs.mono' (h_meas.aestronglyMeasurable.congr h_ae) (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs]
  split_ifs <;> simp [abs_nonneg]

private lemma setIntegral_eq_integral_ite {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : MeasurableSet Ω)
    {f g F : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : IntegrableOn f Ω volume) (hg : IntegrableOn g Ω volume) :
    ∫ x in {x ∈ Ω | f x = g x}, F x =
      ∫ x in Ω, if f x = g x then F x else 0 := by
  let f' := hf.aestronglyMeasurable.mk f
  let g' := hg.aestronglyMeasurable.mk g
  have hf'_meas : Measurable f' := hf.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hg'_meas : Measurable g' := hg.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hf_ae : f =ᵐ[volume.restrict Ω] f' := hf.aestronglyMeasurable.ae_eq_mk
  have hg_ae : g =ᵐ[volume.restrict Ω] g' := hg.aestronglyMeasurable.ae_eq_mk
  let Z' : Set (EuclideanSpace ℝ (Fin n)) := {x | f' x = g' x}
  have hZ'_meas : MeasurableSet Z' := by
    have : Z' = (fun x => f' x - g' x) ⁻¹' {0} := by ext x; simp [Z', sub_eq_zero]
    rw [this]
    exact (hf'_meas.sub hg'_meas) (measurableSet_singleton 0)
  have h_set_ae : ({x ∈ Ω | f x = g x} : Set (EuclideanSpace ℝ (Fin n))) =ᵐ[volume]
      (Ω ∩ Z' : Set (EuclideanSpace ℝ (Fin n))) := by
    have hf_ae' := (ae_restrict_iff' hΩ).mp hf_ae
    have hg_ae' := (ae_restrict_iff' hΩ).mp hg_ae
    filter_upwards [hf_ae', hg_ae'] with x hfx hgx
    change (x ∈ Ω ∧ f x = g x) = (x ∈ Ω ∧ f' x = g' x)
    apply propext
    constructor
    · rintro ⟨hx, hfg⟩; exact ⟨hx, by rw [← hfx hx, ← hgx hx, hfg]⟩
    · rintro ⟨hx, hfg⟩; exact ⟨hx, by rw [hfx hx, hgx hx, hfg]⟩
  rw [setIntegral_congr_set h_set_ae]
  rw [Set.inter_comm, ← Measure.restrict_restrict hZ'_meas, ← integral_indicator hZ'_meas]
  refine integral_congr_ae ?_
  filter_upwards [hf_ae, hg_ae] with x hfx hgx
  simp only [Set.indicator_apply, Set.mem_ofPred_eq, Z']
  split_ifs with h1 h2 h2
  · rfl
  · exfalso; exact h2 (by rw [hfx, hgx, h1])
  · exfalso; exact h1 (by rw [← hfx, ← hgx, h2])
  · rfl

theorem OMA.solution : type_of% @OMA.S_mo_331509.main := by
  intro n k Ω hΩ_open _hΩ_conn _hΩ_fin f hf gs hgs Y g hgY
  have hΩ_meas : MeasurableSet Ω := hΩ_open.measurableSet
  have hg_int : IntegrableOn g Ω volume := integrableOn_span hgs hgY
  constructor
  · intro hmin h hhY
    have hh_int : IntegrableOn h Ω volume := integrableOn_span hgs hhY
    have key : ∀ u ∈ Y, ∫ x in Ω, Real.sign (f x - g x) * u x ≤
        ∫ x in {x ∈ Ω | f x = g x}, |u x| := by
      intro u huY
      have hu_int : IntegrableOn u Ω volume := integrableOn_span hgs huY
      let t : ℕ → ℝ := fun m => ((m : ℝ) + 1)⁻¹
      have ht_pos : ∀ m : ℕ, 0 < t m := fun m => by positivity
      let F : ℕ → EuclideanSpace ℝ (Fin n) → ℝ :=
        fun m x => (|(f x - g x) - t m * u x| - |f x - g x|) / t m
      let L : EuclideanSpace ℝ (Fin n) → ℝ :=
        fun x => if f x = g x then |u x| else -(Real.sign (f x - g x) * u x)
      have hF_meas : ∀ m, AEStronglyMeasurable (F m) (volume.restrict Ω) := by
        intro m
        have h1 : AEStronglyMeasurable (fun x => (f x - g x) - t m * u x) (volume.restrict Ω) :=
          (hf.aestronglyMeasurable.sub hg_int.aestronglyMeasurable).sub
            (hu_int.aestronglyMeasurable.const_mul _)
        have h2 : AEStronglyMeasurable (fun x => f x - g x) (volume.restrict Ω) :=
          hf.aestronglyMeasurable.sub hg_int.aestronglyMeasurable
        exact ((continuous_abs.comp_aestronglyMeasurable h1).sub
          (continuous_abs.comp_aestronglyMeasurable h2)).mul_const (t m)⁻¹
      have h_bound : ∀ m, ∀ᵐ x ∂(volume.restrict Ω), ‖F m x‖ ≤ |u x| := by
        intro m
        refine ae_of_all _ fun x => ?_
        rw [Real.norm_eq_abs, abs_div, abs_of_pos (ht_pos m)]
        rw [div_le_iff₀ (ht_pos m)]
        calc |(|(f x - g x) - t m * u x| - |f x - g x|)|
            ≤ |(f x - g x) - t m * u x - (f x - g x)| := abs_abs_sub_abs_le_abs_sub _ _
          _ = |-(t m * u x)| := by ring_nf
          _ = t m * |u x| := by rw [abs_neg, abs_mul, abs_of_pos (ht_pos m)]
          _ = |u x| * t m := by ring
      have h_lim : ∀ᵐ x ∂(volume.restrict Ω), Filter.Tendsto (fun m => F m x) Filter.atTop (nhds (L x)) := by
        refine ae_of_all _ fun x => ?_
        by_cases hfg : f x = g x
        · simp only [F, L, hfg, sub_self, zero_sub, abs_neg, abs_zero, sub_zero, abs_mul]
          have : (fun m : ℕ => (|t m| * |u x|) / t m) = fun _ => |u x| := by
            ext m
            rw [abs_of_pos (ht_pos m), mul_div_cancel_left₀ _ (ne_of_gt (ht_pos m))]
          rw [this]
          exact tendsto_const_nhds
        · simp only [F, L, hfg]
          have h_tendsto_t : Filter.Tendsto t Filter.atTop (nhds 0) :=
            tendsto_inv_atTop_zero.comp (Filter.tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
          rcases lt_or_gt_of_ne (sub_ne_zero.mpr hfg) with hlt | hgt
          · -- f x - g x < 0
            rw [Real.sign_of_neg hlt, neg_one_mul, neg_neg]
            have h_ev : ∀ᶠ m in Filter.atTop, F m x = u x := by
              have h_small : ∀ᶠ m in Filter.atTop, t m * |u x| < -(f x - g x) := by
                have := h_tendsto_t.mul_const |u x|
                rw [zero_mul] at this
                exact this.eventually (gt_mem_nhds (neg_pos.mpr hlt))
              filter_upwards [h_small] with m hm
              have h_neg : (f x - g x) - t m * u x < 0 := by
                have : t m * u x ≥ -(t m * |u x|) := by
                  nlinarith [neg_abs_le (u x), ht_pos m]
                linarith
              simp only [F]
              rw [abs_of_neg h_neg, abs_of_neg hlt]
              field_simp [ne_of_gt (ht_pos m)]
              ring
            exact tendsto_const_nhds.congr' (h_ev.mono fun _ h => h.symm)
          · -- f x - g x > 0
            rw [Real.sign_of_pos hgt, one_mul]
            have h_ev : ∀ᶠ m in Filter.atTop, F m x = -u x := by
              have h_small : ∀ᶠ m in Filter.atTop, t m * |u x| < f x - g x := by
                have := h_tendsto_t.mul_const |u x|
                rw [zero_mul] at this
                exact this.eventually (gt_mem_nhds hgt)
              filter_upwards [h_small] with m hm
              have h_pos : 0 < (f x - g x) - t m * u x := by
                have : t m * u x ≤ t m * |u x| := by
                  nlinarith [le_abs_self (u x), ht_pos m]
                linarith
              simp only [F]
              rw [abs_of_pos h_pos, abs_of_pos hgt]
              field_simp [ne_of_gt (ht_pos m)]
              ring
            exact tendsto_const_nhds.congr' (h_ev.mono fun _ h => h.symm)
      have h_tendsto_int :=
        tendsto_integral_of_dominated_convergence (fun x => |u x|) hF_meas hu_int.abs h_bound h_lim
      have h_int_nonneg : ∀ m, 0 ≤ ∫ x in Ω, F m x := by
        intro m
        have hg_add_int : IntegrableOn (fun x => f x - (g x + t m * u x)) Ω volume :=
          hf.sub (hg_int.add (hu_int.smul (t m)))
        have hg_sub_int : IntegrableOn (fun x => f x - g x) Ω volume := hf.sub hg_int
        have h_le : ∫ x in Ω, |f x - g x| ≤ ∫ x in Ω, |f x - (g x + t m * u x)| := by
          rw [hmin]
          refine csInf_le ?_ ?_
          · refine ⟨0, ?_⟩
            rintro _ ⟨w, _, rfl⟩
            exact integral_nonneg fun _ => abs_nonneg _
          · exact ⟨g + t m • u, Y.add_mem hgY (Y.smul_mem (t m) huY), rfl⟩
        have h_eq : ∫ x in Ω, F m x =
            ((∫ x in Ω, |f x - (g x + t m * u x)|) - ∫ x in Ω, |f x - g x|) / t m := by
          have h_int_eq : (∫ x in Ω, |f x - g x - t m * u x| - |f x - g x|) =
              ∫ x in Ω, |f x - (g x + t m * u x)| - |f x - g x| := by
            congr 1; ext x; ring_nf
          simp only [F]
          rw [integral_div, h_int_eq, integral_sub hg_add_int.abs hg_sub_int.abs]
        rw [h_eq]
        exact div_nonneg (sub_nonneg.mpr h_le) (le_of_lt (ht_pos m))
      have hL_nonneg : 0 ≤ ∫ x in Ω, L x :=
        ge_of_tendsto h_tendsto_int (Filter.Eventually.of_forall h_int_nonneg)
      have hL_eq : ∫ x in Ω, L x =
          (∫ x in Ω, if f x = g x then |u x| else 0) - ∫ x in Ω, Real.sign (f x - g x) * u x := by
        have h1 : L = fun x => (if f x = g x then |u x| else 0) - Real.sign (f x - g x) * u x := by
          ext x
          by_cases hfg : f x = g x
          · simp [L, hfg, Real.sign_zero]
          · simp [L, hfg]
        rw [h1]
        have h_sign_int : IntegrableOn (fun x => Real.sign (f x - g x) * u x) Ω volume :=
          integrableOn_sign_mul hf hg_int hu_int
        have h_ite_int : IntegrableOn (fun x => if f x = g x then |u x| else 0) Ω volume :=
          integrableOn_ite_eq hf hg_int hu_int
        exact integral_sub h_ite_int h_sign_int
      rw [hL_eq] at hL_nonneg
      rw [setIntegral_eq_integral_ite hΩ_meas hf hg_int]
      linarith
    rw [abs_le]
    refine ⟨?_, key h hhY⟩
    have h_neg := key (-h) (Y.neg_mem hhY)
    simp only [Pi.neg_apply, mul_neg, integral_neg, abs_neg] at h_neg
    linarith
  · intro h_char
    refine le_antisymm ?_ ?_
    · refine le_csInf ?_ ?_
      · exact ⟨_, ⟨g, hgY, rfl⟩⟩
      · rintro _ ⟨h0, hh0Y, rfl⟩
        let u := h0 - g
        have huY : u ∈ Y := Y.sub_mem hh0Y hgY
        have hu_int : IntegrableOn u Ω volume := integrableOn_span hgs huY
        have h_fg_int : IntegrableOn (fun x => f x - g x) Ω volume := hf.sub hg_int
        have h_fh0_int : IntegrableOn (fun x => f x - h0 x) Ω volume :=
          hf.sub (integrableOn_span hgs hh0Y)
        have h_sign_int : IntegrableOn (fun x => Real.sign (f x - g x) * u x) Ω volume :=
          integrableOn_sign_mul hf hg_int hu_int
        have h_char_u : ∫ x in Ω, Real.sign (f x - g x) * u x ≤
            ∫ x in Ω, if f x = g x then |u x| else 0 := by
          rw [← setIntegral_eq_integral_ite hΩ_meas hf hg_int]
          exact (abs_le.mp (h_char u huY)).2
        have h_ptwise : ∀ x, |f x - g x| + (if f x = g x then |u x| else 0) -
            Real.sign (f x - g x) * u x ≤ |f x - h0 x| := by
          intro x
          have h_eq : f x - h0 x = (f x - g x) - u x := by simp [u]
          rw [h_eq]
          by_cases hfg : f x = g x
          · simp [hfg, Real.sign_zero]
          · rw [if_neg hfg]
            rcases lt_or_gt_of_ne (sub_ne_zero.mpr hfg) with hlt | hgt
            · rw [abs_of_neg hlt, Real.sign_of_neg hlt]
              nlinarith [neg_abs_le ((f x - g x) - u x)]
            · rw [abs_of_pos hgt, Real.sign_of_pos hgt]
              nlinarith [le_abs_self ((f x - g x) - u x)]
        have h_ite_int : IntegrableOn (fun x => if f x = g x then |u x| else 0) Ω volume :=
          integrableOn_ite_eq hf hg_int hu_int
        calc ∫ x in Ω, |f x - g x|
            ≤ (∫ x in Ω, |f x - g x|) + ((∫ x in Ω, if f x = g x then |u x| else 0) -
                ∫ x in Ω, Real.sign (f x - g x) * u x) := by linarith
          _ = ∫ x in Ω, (|f x - g x| + (if f x = g x then |u x| else 0) -
                Real.sign (f x - g x) * u x) := by
              rw [← add_sub_assoc]
              have h_add : (∫ x in Ω, |f x - g x|) + (∫ x in Ω, if f x = g x then |u x| else 0) =
                  ∫ x in Ω, |f x - g x| + (if f x = g x then |u x| else 0) :=
                (integral_add h_fg_int.abs h_ite_int).symm
              rw [h_add]
              exact (integral_sub (h_fg_int.abs.add h_ite_int) h_sign_int).symm
          _ ≤ ∫ x in Ω, |f x - h0 x| := by
              refine integral_mono ?_ h_fh0_int.abs h_ptwise
              exact (h_fg_int.abs.add h_ite_int).sub h_sign_int
    · refine csInf_le ?_ ?_
      · refine ⟨0, ?_⟩
        rintro _ ⟨w, _, rfl⟩
        exact integral_nonneg fun _ => abs_nonneg _
      · exact ⟨g, hgY, rfl⟩
