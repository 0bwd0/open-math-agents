import OMAStatements.S_mo_292113
import Mathlib
open Set MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_292113.main := by
  intro n r hr c b
  let S := {p : (Fin n → ℝ) × ℝ | p.1 ∈ OMA.S_mo_292113.cube n ∧ p.2 ∈ Icc 0 1 ∧
    (∑ i, (p.1 i - c i)^2) + (p.2 - b)^2 ≤ r^2}
  have hc : MeasurableSet (OMA.S_mo_292113.cube n) := measurableSet_Icc
  have hs : MeasurableSet S := by
    refine (measurable_fst hc).inter ((measurable_snd measurableSet_Icc).inter ?_)
    exact measurableSet_le (f := fun p : (Fin n → ℝ) × ℝ =>
      (∑ i, (p.1 i - c i)^2) + (p.2 - b)^2) (g := fun _ => r^2) (by fun_prop) (by fun_prop)
  change volume S = _
  rw [Measure.volume_eq_prod (Fin n → ℝ) ℝ, Measure.prod_apply hs, ← lintegral_indicator hc]
  apply lintegral_congr
  intro u
  by_cases hu : u ∈ OMA.S_mo_292113.cube n
  · rw [indicator_of_mem hu]
    by_cases h : 0 ≤ OMA.S_mo_292113.residual r c u
    · have he : Prod.mk u ⁻¹' S = Icc (0:ℝ) 1 ∩ Icc (b - Real.sqrt (OMA.S_mo_292113.residual r c u)) (b + Real.sqrt (OMA.S_mo_292113.residual r c u)) := by
        ext t
        change (u ∈ OMA.S_mo_292113.cube n ∧ t ∈ Icc 0 1 ∧ _ + (t-b)^2 ≤ r^2) ↔ t ∈ Icc 0 1 ∧ _ ≤ t ∧ t ≤ _
        simp only [hu, true_and]
        apply and_congr_right
        intro _
        have heq := Real.sq_sqrt h
        have hn := Real.sqrt_nonneg (OMA.S_mo_292113.residual r c u)
        have hh : (∑ i, (u i - c i)^2) + (t-b)^2 ≤ r^2 ↔ |t-b| ≤ Real.sqrt (OMA.S_mo_292113.residual r c u) := by
          rw [← sq_le_sq₀ (abs_nonneg _) hn, sq_abs, heq]
          unfold OMA.S_mo_292113.residual
          constructor <;> intro hh <;> linarith
        rw [hh, abs_le]
        constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith
      rw [he, Icc_inter_Icc, Real.volume_Icc]
    · have he : Prod.mk u ⁻¹' S = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro t ht
        have ht' : (∑ i, (u i - c i)^2) + (t-b)^2 ≤ r^2 := ht.2.2
        apply h
        unfold OMA.S_mo_292113.residual
        nlinarith [sq_nonneg (t-b)]
      rw [he, measure_empty, Real.sqrt_eq_zero_of_nonpos (le_of_lt (lt_of_not_ge h)), add_zero, sub_zero]
      symm
      exact ENNReal.ofReal_of_nonpos (sub_nonpos.mpr ((min_le_right _ _).trans (le_max_right _ _)))
  · rw [indicator_of_notMem hu]
    have he : Prod.mk u ⁻¹' S = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro t ht
      exact hu ht.1
    rw [he, measure_empty]
