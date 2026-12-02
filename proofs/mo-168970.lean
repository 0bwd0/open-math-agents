import OMAStatements.S_mo_168970
import Mathlib

namespace OMA.W246B
open MeasureTheory ProbabilityTheory Set Cardinal

theorem img1 (A : Set ℝ) : (· / 3) '' A = (fun x : ℝ => 3 * x) ⁻¹' A := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    show 3 * (x / 3) ∈ A
    rwa [mul_div_cancel₀ x (by norm_num : (3:ℝ) ≠ 0)]
  · intro hy
    exact ⟨3 * y, hy, by ring⟩

theorem img2 (A : Set ℝ) : (fun x : ℝ => (2 + x) / 3) '' A =
    (fun x : ℝ => 3 * x) ⁻¹' ((fun y => y + (-2)) ⁻¹' A) := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    show 3 * ((2 + x) / 3) + -2 ∈ A
    convert hx using 1
    ring
  · intro hy
    exact ⟨3 * y + -2, hy, by ring⟩

theorem vol_pre (n : ℕ) : volume (preCantorSet n) ≤ ENNReal.ofReal ((2/3 : ℝ) ^ n) := by
  induction n with
  | zero => simp [Real.volume_Icc]
  | succ n ih =>
    rw [preCantorSet_succ, img1, img2]
    refine (measure_union_le _ _).trans ?_
    rw [Real.volume_preimage_mul_left (by norm_num), Real.volume_preimage_mul_left (by norm_num),
      measure_preimage_add_right]
    have h3 : |(3:ℝ)⁻¹| = 1/3 := by norm_num
    rw [h3, ← two_mul]
    calc 2 * (ENNReal.ofReal (1/3) * volume (preCantorSet n))
        ≤ 2 * (ENNReal.ofReal (1/3) * ENNReal.ofReal ((2/3 : ℝ) ^ n)) := by gcongr
      _ = ENNReal.ofReal ((2/3 : ℝ) ^ (n+1)) := by
        rw [← ENNReal.ofReal_mul (by norm_num), show (2:ENNReal) = ENNReal.ofReal 2 by simp,
          ← ENNReal.ofReal_mul (by norm_num)]
        congr 1
        ring

theorem vol_cantor : volume cantorSet = 0 := by
  have h : ∀ n, volume cantorSet ≤ ENNReal.ofReal ((2/3 : ℝ) ^ n) := fun n =>
    (measure_mono (iInter_subset _ n)).trans (vol_pre n)
  have ht : Filter.Tendsto (fun n : ℕ => ENNReal.ofReal ((2/3 : ℝ) ^ n)) Filter.atTop (nhds 0) := by
    rw [← ENNReal.ofReal_zero]
    exact ENNReal.tendsto_ofReal (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
  exact le_antisymm (ge_of_tendsto' ht h) bot_le

theorem borel_card : Cardinal.mk {s : Set ℝ | MeasurableSet s} ≤ 𝔠 := by
  have e : (inferInstance : MeasurableSpace ℝ) =
      MeasurableSpace.generateFrom (⋃ (a : ℚ) (b : ℚ) (_ : a < b), {Ioo (a : ℝ) (b : ℝ)}) := by
    rw [← Real.borel_eq_generateFrom_Ioo_rat]; rfl
  have := MeasurableSpace.cardinal_measurableSet_le_continuum
    (s := ⋃ (a : ℚ) (b : ℚ) (_ : a < b), {Ioo (a : ℝ) (b : ℝ)}) ?_
  · rw [← e] at this
    exact this
  · have hc : (⋃ (a : ℚ) (b : ℚ) (_ : a < b), {Ioo (a : ℝ) (b : ℝ)}).Countable := by
      apply countable_iUnion; intro a; apply countable_iUnion; intro b
      apply countable_iUnion; intro _; exact countable_singleton _
    exact (Cardinal.mk_le_aleph0_iff.2 hc.to_subtype).trans Cardinal.aleph0_le_continuum

theorem cantor_card : Cardinal.mk (Set cantorSet) > 𝔠 := by
  have h1 : Cardinal.mk cantorSet = 𝔠 := by
    rw [Cardinal.mk_congr cantorSetEquivNatToBool]
    simp
  rw [Cardinal.mk_set, h1]
  exact Cardinal.cantor _

theorem exists_nonBorel : ∃ C ⊆ cantorSet, ¬ MeasurableSet C := by
  by_contra hne
  push Not at hne
  have hinj : Function.Injective
      (fun S : Set cantorSet => (⟨Subtype.val '' S, hne _ (by simp)⟩ :
        {s : Set ℝ | MeasurableSet s})) := by
    intro S T hST
    simp only [Subtype.mk.injEq] at hST
    exact (Set.image_injective.2 Subtype.val_injective) hST
  have := (Cardinal.mk_le_of_injective hinj).trans borel_card
  exact absurd this (not_le.2 cantor_card)

def toR (μ : Measure ℝ) (ω : NullMeasurableSpace ℝ μ) : ℝ := ω

theorem measurable_toR (μ : Measure ℝ) : Measurable (toR μ) := fun s hs => by
  show NullMeasurableSet s μ
  exact hs.nullMeasurableSet

end OMA.W246B

open MeasureTheory ProbabilityTheory Set in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_168970.main) := by
  intro hmain
  obtain ⟨C, hCsub, hCnm⟩ := OMA.W246B.exists_nonBorel
  let μ0 : Measure ℝ := gaussianReal 0 1
  have hnull : ∀ h : ℝ, μ0 {ω : ℝ | ω - h ∈ C} = 0 := by
    intro h
    apply gaussianReal_absolutelyContinuous 0 one_ne_zero
    apply measure_mono_null (t := (fun ω => ω + (-h)) ⁻¹' cantorSet)
    · intro ω hω
      exact hCsub (by simpa [sub_eq_add_neg] using hω)
    · rw [measure_preimage_add_right]
      exact OMA.W246B.vol_cantor
  let P : Measure (NullMeasurableSpace ℝ μ0) := μ0.completion
  have hP : IsProbabilityMeasure P := ⟨by
    show μ0 univ = 1
    exact measure_univ⟩
  let W : ℝ → NullMeasurableSpace ℝ μ0 → ℝ := fun h ω =>
    h * (OMA.W246B.toR μ0 ω) + C.indicator (fun _ => (1:ℝ)) ((OMA.W246B.toR μ0 ω) - h)
  have hid : Measurable (fun ω : NullMeasurableSpace ℝ μ0 => (OMA.W246B.toR μ0 ω)) :=
    OMA.W246B.measurable_toR μ0
  have hae : ∀ h, W h =ᵐ[P] (fun ω => h * (OMA.W246B.toR μ0 ω)) := by
    intro h
    have := measure_eq_zero_iff_ae_notMem.1 (hnull h)
    filter_upwards [this] with ω hω
    simp only [W]
    rw [indicator_of_notMem (show (OMA.W246B.toR μ0 ω) - h ∉ C from hω), add_zero]
  have hW : ∀ h, Measurable (W h) := fun h =>
    (hid.const_mul h).congr_ae (hae h).symm
  have hmap : ∀ c : ℝ, Measure.map (fun ω : NullMeasurableSpace ℝ μ0 => c * (OMA.W246B.toR μ0 ω)) P =
      Measure.map (fun x : ℝ => c * x) μ0 := by
    intro c
    ext s hs
    rw [Measure.map_apply (hid.const_mul c) hs, Measure.map_apply (measurable_const_mul c) hs]
    rfl
  have hlaw : ∀ (n : ℕ) (hs : Fin n → ℝ) (a : Fin n → ℝ),
      Measure.map (fun ω => ∑ i, a i * W (hs i) ω) P
        = gaussianReal 0 (‖∑ i, a i • hs i‖₊ ^ 2) := by
    intro n hs a
    have hall : ∀ᵐ ω ∂P, ∀ i, W (hs i) ω = hs i * (OMA.W246B.toR μ0 ω) := ae_all_iff.2 (fun i => hae (hs i))
    have hcongr : (fun ω => ∑ i, a i * W (hs i) ω) =ᵐ[P]
        (fun ω => (∑ i, a i * hs i) * (OMA.W246B.toR μ0 ω)) := by
      filter_upwards [hall] with ω hω
      simp only [hω, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [Measure.map_congr hcongr, hmap, gaussianReal_map_const_mul]
    simp only [mul_zero, mul_one, smul_eq_mul]
    congr 1
    ext
    simp
  have key := hmain ℝ (NullMeasurableSpace ℝ μ0) P W inferInstance hW hlaw
  obtain ⟨ω, hω⟩ := key.exists
  have h2 : Measurable (fun x : ℝ => W x ω - x * (OMA.W246B.toR μ0 ω)) :=
    hω.sub (measurable_id.mul_const _)
  have h3 : Measurable (fun x : ℝ => (fun y : ℝ => W y ω - y * (OMA.W246B.toR μ0 ω)) ((OMA.W246B.toR μ0 ω) - x)) :=
    h2.comp (measurable_const.sub measurable_id)
  have h4 : (fun x : ℝ => (fun y : ℝ => W y ω - y * (OMA.W246B.toR μ0 ω)) ((OMA.W246B.toR μ0 ω) - x)) =
      C.indicator (fun _ => (1:ℝ)) := by
    funext x
    simp [W]
  rw [h4, measurable_indicator_const_iff] at h3
  exact hCnm h3
