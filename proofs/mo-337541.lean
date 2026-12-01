import OMAStatements.S_mo_337541
import Mathlib
open OMA.S_mo_337541 MeasureTheory Set

private lemma respMeas : Measurable response := by
  unfold response
  exact Measurable.ite measurableSet_Iic measurable_const measurable_const

private lemma probZ : IsProbabilityMeasure lawZ := by
  constructor
  simp [lawZ, Real.volume_Ioc]

private lemma atomZ (a : ℝ) (ha : a = 0 ∨ a = 1) :
    ((lawZ.map response) {a}).toReal = 1/2 := by
  rw [Measure.map_apply respMeas (measurableSet_singleton _), lawZ,
    Measure.restrict_apply (respMeas (measurableSet_singleton _))]
  rcases ha with rfl | rfl
  · have h : response ⁻¹' {0} ∩ Ioc 0 1 = Ioc 0 (1/2 : ℝ) := by
      ext x
      simp [response, Set.mem_Ioc]
      constructor
      · rintro ⟨h1,h2,_⟩; exact ⟨h2,h1⟩
      · rintro ⟨h1,h2⟩; exact ⟨h2,h1,by linarith⟩
    rw [h, Real.volume_Ioc]
    norm_num
  · have h : response ⁻¹' {1} ∩ Ioc 0 1 = Ioc (1/2 : ℝ) 1 := by
      ext x
      simp [response, Set.mem_Ioc]
      intro h _; linarith
    rw [h, Real.volume_Ioc]
    norm_num

private lemma noAtom (p : Polynomial ℝ) (a : ℝ) (h : p ≠ Polynomial.C a) :
    (lawZ.map (fun x => p.eval x)) {a} = 0 := by
  rw [Measure.map_apply p.continuous.measurable (measurableSet_singleton _)]
  have hf := Polynomial.finite_setOfPred_isRoot (sub_ne_zero.mpr h)
  have he : (fun x => p.eval x) ⁻¹' {a} = {x | (p - Polynomial.C a).IsRoot x} := by
    ext x
    simp [Polynomial.IsRoot, sub_eq_zero]
  rw [he]
  exact Measure.restrict_le_self _ |>.trans_eq (hf.measure_zero volume) |>.antisymm zero_le

theorem OMA.solution : type_of% @OMA.S_mo_337541.main := by
  letI := probZ
  refine ⟨probZ, Measure.restrict_le_self.absolutelyContinuous, ?_, respMeas, ?_, ?_⟩
  · intro k
    exact (Continuous.integrableOn_Icc (by fun_prop : Continuous (fun x : ℝ => |x| ^ k))).mono_set Ioc_subset_Icc_self
  · apply (integrable_const (1 : ℝ)).mono' (respMeas.pow_const 2).aestronglyMeasurable
    filter_upwards with x
    simp only [response]; split_ifs <;> norm_num
  · intro P h
    obtain ⟨N, hN⟩ := h (1/2) (by norm_num)
    obtain ⟨a, ha, hp⟩ : ∃ a : ℝ, (a = 0 ∨ a = 1) ∧ P N ≠ Polynomial.C a := by
      by_cases hz : P N = Polynomial.C 0
      · exact ⟨1, Or.inr rfl, by simp [hz]⟩
      · exact ⟨0, Or.inl rfl, hz⟩
    have hh := hN N le_rfl {a} (measurableSet_singleton _)
    rw [noAtom _ _ hp, atomZ _ ha] at hh
    norm_num at hh
