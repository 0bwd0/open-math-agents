import OMAStatements.S_mo_307806
import Mathlib
open MeasureTheory Filter Topology NNReal Cardinal in
theorem exists_nonmeas_253 : ∃ A : Set ℝ≥0, ¬ MeasurableSet A := by
  by_contra h
  simp only [not_exists, not_not] at h
  obtain ⟨b, hbc, hb⟩ := MeasurableSpace.CountablyGenerated.isCountablyGenerated (α := ℝ≥0)
  have h1 : #{ t | @MeasurableSet ℝ≥0 (MeasurableSpace.generateFrom b) t } ≤ 𝔠 :=
    MeasurableSpace.cardinal_measurableSet_le_continuum
      (hbc.le_aleph0.trans aleph0_le_continuum)
  rw [← hb] at h1
  have h2 : { t : Set ℝ≥0 | MeasurableSet t } = Set.univ := Set.eq_univ_of_forall h
  rw [h2, mk_univ, mk_set] at h1
  have h3 : 𝔠 ≤ #ℝ≥0 := by
    have : #(Set.Ici (0:ℝ)) = #ℝ≥0 := Cardinal.mk_congr (Equiv.refl _)
    rw [← this, mk_Ici_real]
  have := cantor (#ℝ≥0)
  exact absurd (h1.trans h3) (not_le.mpr this)

open MeasureTheory Filter Topology NNReal in
theorem OMA.solution : type_of% @OMA.S_mo_307806.main := by
  intro h
  obtain ⟨A, hA⟩ := exists_nonmeas_253
  let m : MeasurableSpace Bool := ⊤
  let ℱ : Filtration ℝ≥0 m := Filtration.const ℝ≥0 (⊤ : MeasurableSpace Bool) le_rfl
  let X : ℝ≥0 → Bool → ℝ := fun t ω => if ω then 0 else A.indicator 1 t
  have hP : IsProbabilityMeasure (Measure.dirac true : Measure Bool) := inferInstance
  have key := h Bool m (Measure.dirac true) ℱ X ⟨fun s _ => trivial, ⟨fun t => le_top⟩⟩
    (fun t => fun s _ => trivial) ?_
  · apply hA
    have hn : ∀ n : ℕ, MeasurableSet (A ∩ Set.Iic (n : ℝ≥0)) := by
      intro n
      have hm := key (n : ℝ≥0)
      have hf : Measurable fun s : Set.Iic (n : ℝ≥0) => X s.1 false :=
        hm.comp (f := fun s : Set.Iic (n : ℝ≥0) => (s, false))
          (measurable_id.prodMk measurable_const)
      have : MeasurableSet ((fun s : Set.Iic (n : ℝ≥0) => X s.1 false) ⁻¹' {1}) :=
        hf (measurableSet_singleton 1)
      have he : A ∩ Set.Iic (n : ℝ≥0) = Subtype.val ''
          ((fun s : Set.Iic (n : ℝ≥0) => X s.1 false) ⁻¹' {1}) := by
        ext x
        simp only [X, Set.mem_inter_iff, Set.mem_image, Set.mem_preimage, Set.mem_singleton_iff]
        constructor
        · rintro ⟨hx, hx2⟩
          exact ⟨⟨x, hx2⟩, by simp [Set.indicator_of_mem hx], rfl⟩
        · rintro ⟨⟨y, hy⟩, h1, rfl⟩
          refine ⟨?_, hy⟩
          by_contra hc
          simp [Set.indicator_of_notMem hc] at h1
      rw [he]
      exact MeasurableSet.subtype_image measurableSet_Iic this
    have : A = ⋃ n : ℕ, A ∩ Set.Iic (n : ℝ≥0) := by
      ext x
      simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_Iic]
      constructor
      · intro hx
        obtain ⟨n, hn⟩ := exists_nat_ge x
        exact ⟨n, hx, hn⟩
      · rintro ⟨n, hx, -⟩
        exact hx
    rw [this]
    exact MeasurableSet.iUnion hn
  · rw [ae_dirac_iff]
    · intro t
      simp only [X, if_true]
      exact ⟨continuousWithinAt_const, 0, tendsto_const_nhds⟩
    · exact MeasurableSet.of_discrete
