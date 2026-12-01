import OMAStatements.S_mo_283791
import Mathlib
open MeasureTheory Set OMA.S_mo_283791
open scoped ENNReal
private def wedge (g : ℝ) : Set (ℝ × ℝ) := {p | p.1 ∈ Ioo 0 (g/2) ∧ p.2 ∈ Ioo (g/2) (p.1 + g/2)}
private theorem measW (g : ℝ) : MeasurableSet (wedge g) := by
  unfold wedge
  exact (measurable_fst measurableSet_Ioo).inter ((measurableSet_lt measurable_const measurable_snd).inter (measurableSet_lt measurable_snd (measurable_fst.add measurable_const)))
private theorem areaW (g : ℝ) (hg : 0 < g) : (volume.prod volume) (wedge g) = ENNReal.ofReal (g^2/8) := by
  rw [Measure.prod_apply (measW g)]
  have h (x : ℝ) : volume (Prod.mk x ⁻¹' wedge g) = (Ioo 0 (g/2)).indicator (fun t : ℝ => ENNReal.ofReal t) x := by
    by_cases hx : x ∈ Ioo 0 (g/2)
    · rw [indicator_of_mem hx]
      have he : Prod.mk x ⁻¹' wedge g = Ioo (g/2) (x+g/2) := by
        ext y
        exact ⟨And.right, fun hy => ⟨hx, hy⟩⟩
      rw [he, Real.volume_Ioo]
      ring_nf
    · rw [indicator_of_notMem hx]
      have he : Prod.mk x ⁻¹' wedge g = ∅ := by
        ext y
        exact ⟨fun hy => (hx hy.1).elim, fun hy => False.elim hy⟩
      simp [he]
  simp_rw [h]
  rw [lintegral_indicator measurableSet_Ioo, ← ofReal_integral_eq_lintegral_ofReal]
  · congr 1
    rw [← integral_Icc_eq_integral_Ioo, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by positivity : 0 ≤ g/2), integral_id]
    ring
  · exact (continuous_id.continuousOn.integrableOn_Icc).mono_set Ioo_subset_Icc_self
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx using hx.1.le

theorem OMA.solution : type_of% @OMA.S_mo_283791.main := by
  intro g hg
  have he : event g = wedge g ∪ Prod.swap ⁻¹' wedge g := by
    ext ⟨x,y⟩
    change ((_ ∧ _) ∧ _) ↔ _
    simp only [wedge,mem_ofPred_eq,mem_Icc,mem_Ioo,mem_union,mem_preimage,Prod.swap_prod_mk]
    rcases le_total x y with h | h
    · simp only [min_eq_left h,max_eq_right h]
      constructor <;> intro hh <;> grind
    · simp only [min_eq_right h,max_eq_left h]
      constructor <;> intro hh <;> grind
  have hd : Disjoint (wedge g) (Prod.swap ⁻¹' wedge g) := by
    rw [Set.disjoint_left]
    intro p hp hq
    exact (not_lt_of_ge hp.1.2.le) hq.2.1
  have hs := Measure.measurePreserving_swap (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
  rw [he, measure_union hd (measurable_swap (measW g)), hs.measure_preimage (measW g).nullMeasurableSet, areaW g hg, Measure.prod_prod, Real.volume_Icc, sub_zero]
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul hg.le, ← ENNReal.ofReal_div_of_pos (by positivity)]
  have h : (g^2/8+g^2/8)/(g*g) = 1/4 := by field_simp; ring
  rw [h, ENNReal.ofReal_div_of_pos (by norm_num)]
  norm_num
