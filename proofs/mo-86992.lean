import OMAStatements.S_mo_86992
import Mathlib

open MeasureTheory ProbabilityTheory in
theorem OMA.S_mo_86992.exists_nonmeas : ∃ S : Set OMA.S_mo_86992.I, ¬ MeasurableSet S := by
  by_contra h
  push Not at h
  have h1 : Cardinal.mk (Set OMA.S_mo_86992.I) ≤ Cardinal.mk {t : Set OMA.S_mo_86992.I | MeasurableSet t} := by
    refine Cardinal.mk_le_of_injective (f := fun t => (⟨t, h t⟩ : {t : Set OMA.S_mo_86992.I | MeasurableSet t})) ?_
    intro a b hab
    simpa using congrArg Subtype.val hab
  have h2 : Cardinal.mk {t : Set OMA.S_mo_86992.I | MeasurableSet t} ≤ Cardinal.continuum := by
    have := MeasurableSpace.cardinal_measurableSet_le_continuum
      (s := MeasurableSpace.countableGeneratingSet OMA.S_mo_86992.I)
      ((MeasurableSpace.countable_countableGeneratingSet).le_aleph0.trans Cardinal.aleph0_le_continuum)
    rwa [MeasurableSpace.generateFrom_countableGeneratingSet] at this
  have h3 : Cardinal.mk OMA.S_mo_86992.I = Cardinal.continuum := Cardinal.mk_Ioo_real (by norm_num)
  have h4 := Cardinal.cantor (Cardinal.mk OMA.S_mo_86992.I)
  rw [← Cardinal.mk_set, h3] at h4
  exact absurd (h1.trans h2) (not_le.mpr h4)

open MeasureTheory ProbabilityTheory in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_86992.main) := by
  intro hmain
  obtain ⟨S, hS⟩ := OMA.S_mo_86992.exists_nonmeas
  classical
  have hleb : IsProbabilityMeasure OMA.S_mo_86992.leb := by
    constructor
    unfold OMA.S_mo_86992.leb
    rw [Measure.comap_apply _ Subtype.val_injective
      (fun s hs => MeasurableSet.subtype_image measurableSet_Ioo hs) _ MeasurableSet.univ]
    simp only [Set.image_univ, Subtype.range_coe_subtype]
    exact Real.volume_Ioo.trans (by norm_num)
  have hsing : ∀ y : OMA.S_mo_86992.I, OMA.S_mo_86992.leb {y} = 0 := by
    intro y
    unfold OMA.S_mo_86992.leb
    rw [Measure.comap_apply _ Subtype.val_injective
      (fun s hs => MeasurableSet.subtype_image measurableSet_Ioo hs) _ (measurableSet_singleton y)]
    simp
  let ρ : OMA.S_mo_86992.I → OMA.S_mo_86992.I → ℝ :=
    fun y x => if x = y then (if y ∈ S then 2 else 1) else 1
  let x0 : OMA.S_mo_86992.I := ⟨1/2, by norm_num, by norm_num⟩
  have key := hmain (Measure.dirac x0) ((Measure.dirac x0).compProd (Kernel.const _ OMA.S_mo_86992.leb))
    (Kernel.const _ OMA.S_mo_86992.leb) ρ inferInstance inferInstance inferInstance rfl ?_
  · have hG : Measurable (fun y : OMA.S_mo_86992.I => ρ y y) :=
      key.comp (measurable_id.prodMk measurable_id)
    apply hS
    have : S = (fun y : OMA.S_mo_86992.I => ρ y y) ⁻¹' {2} := by
      ext y
      by_cases hy : y ∈ S <;> simp [ρ, hy]
    rw [this]
    exact hG (measurableSet_singleton 2)
  · intro y
    refine ⟨?_, ?_, ?_⟩
    · exact Measurable.ite (measurableSet_singleton y) measurable_const measurable_const
    · intro x
      simp only [ρ]
      split_ifs <;> norm_num
    · rw [Kernel.const_apply]
      conv_lhs => rw [← withDensity_one (μ := OMA.S_mo_86992.leb)]
      apply withDensity_congr_ae
      have : ∀ᵐ x ∂OMA.S_mo_86992.leb, x ≠ y := by
        rw [ae_iff]
        simpa using hsing y
      filter_upwards [this] with x hx
      simp [ρ, hx]
