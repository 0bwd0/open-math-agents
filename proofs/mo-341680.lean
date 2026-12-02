import OMAStatements.S_mo_341680
import Mathlib

namespace OMA.S_mo_341680.Sol

open MeasureTheory ProbabilityTheory
open scoped ENNReal

theorem zero_mem_support : ∀ (n a b : ℕ), (0 : ℕ) ∈ (OMA.S_mo_341680.maxGapLaw n a b).support
  | 0, a, b => by simp [OMA.S_mo_341680.maxGapLaw]
  | n + 1, a, b => by
    rw [OMA.S_mo_341680.maxGapLaw, PMF.mem_support_bind_iff]
    refine ⟨((0 : Fin (a + 1)), (0 : Fin (b + 1))), by simp, ?_⟩
    rw [PMF.mem_support_map_iff]
    refine ⟨0, ?_, ?_⟩
    · simpa using zero_mem_support n 0 0
    · simp [OMA.S_mo_341680.gap]

theorem support_le : ∀ (n a b r : ℕ), r ∈ (OMA.S_mo_341680.maxGapLaw n a b).support →
    r ≤ max a b
  | 0, a, b, r, h => by
    simp [OMA.S_mo_341680.maxGapLaw] at h
    omega
  | n + 1, a, b, r, h => by
    rw [OMA.S_mo_341680.maxGapLaw, PMF.mem_support_bind_iff] at h
    obtain ⟨ij, _, h⟩ := h
    rw [PMF.mem_support_map_iff] at h
    obtain ⟨s, hs, rfl⟩ := h
    have h1 := ij.1.isLt
    have h2 := ij.2.isLt
    have := support_le n ij.1 ij.2 s hs
    simp only [OMA.S_mo_341680.gap]
    omega

end OMA.S_mo_341680.Sol

open MeasureTheory ProbabilityTheory in
open scoped ENNReal in
theorem OMA.solution : type_of% @OMA.S_mo_341680.main := by
  intro n a b t
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [OMA.S_mo_341680.gapCDF, OMA.S_mo_341680.maxGapLaw]
  · rw [OMA.S_mo_341680.gapCDF, OMA.S_mo_341680.maxGapLaw,
      PMF.toMeasure_bind_apply (hs := measurableSet_Iic), tsum_fintype]
    refine Finset.sum_congr rfl fun ij _ => ?_
    rw [PMF.uniformOfFintype_apply]
    congr 1
    · simp [Fintype.card_prod, Fintype.card_fin]
    · rw [PMF.toMeasure_map_apply (hf := measurable_from_top) (hs := measurableSet_Iic)]
      split_ifs with hg
      · congr 1
        ext r
        simp [hg]
      · have : (max (OMA.S_mo_341680.gap ij.1 ij.2)) ⁻¹' Set.Iic t = ∅ := by
          ext r
          simp
          omega
        rw [this]
        simp
  · intro z
    rw [OMA.S_mo_341680.gapCDF]
    congr 1
    ext r
    simp only [Set.mem_ofPred_eq, Set.mem_Iic, OMA.S_mo_341680.extendedLog]
    split_ifs with hr
    · simp [hr]
    · have hr' : (0 : ℝ) < r := by exact_mod_cast Nat.pos_of_ne_zero hr
      rw [EReal.coe_le_coe_iff, Real.log_le_iff_le_exp hr', Nat.le_floor_iff (Real.exp_pos z).le]
  · intro μ pos neg
    have hpos : pos < ⊤ := by
      simp only [pos, μ]
      rw [lintegral_countable']
      rw [tsum_eq_sum (s := Finset.range (max a b + 1))]
      · refine ENNReal.sum_lt_top.mpr fun r _ => ?_
        refine ENNReal.mul_lt_top ?_ ?_
        · unfold OMA.S_mo_341680.extendedLog
          split_ifs
          · simp
          · simp
        · exact measure_lt_top _ _
      · intro r hr
        have : (OMA.S_mo_341680.maxGapLaw (n + 1) a b).toMeasure {r} = 0 := by
          rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton r)]
          by_contra hne
          have := OMA.S_mo_341680.Sol.support_le (n + 1) a b r hne
          simp at hr
          omega
        rw [this, mul_zero]
    have hneg : neg = ⊤ := by
      simp only [neg, μ]
      rw [lintegral_countable']
      refine ENNReal.tsum_eq_top_of_eq_top ⟨0, ?_⟩
      rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton 0)]
      have h0 := OMA.S_mo_341680.Sol.zero_mem_support (n + 1) a b
      have h1 : (-OMA.S_mo_341680.extendedLog 0).toENNReal = ⊤ := by
        simp [OMA.S_mo_341680.extendedLog]
      rw [h1]
      exact ENNReal.top_mul ((PMF.mem_support_iff _ _).mp h0)
    refine ⟨hpos, ?_⟩
    rw [hneg]
    simp
