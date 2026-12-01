import OMAStatements.S_mo_165744
import Mathlib
open Set MeasureTheory OMA.S_mo_165744
open scoped ContDiff
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_165744.main) := by
  classical
  intro h
  let E := Space 2
  have hc : ConvexOn ℝ univ (fun x : E => ‖x‖) := by
    refine ⟨convex_univ, ?_⟩
    intro x hx y hy a b ha hb hab
    simpa [norm_smul, Real.norm_eq_abs, abs_of_nonneg ha, abs_of_nonneg hb] using norm_add_le (a • x) (b • y)
  have ha : ACHessian univ (fun x : E => ‖x‖) := by
    intro v
    have hm : volume (Submodule.span ℝ ({v} : Set E) : Set E) = 0 := by
      apply Measure.addHaar_submodule
      intro he
      have hh := finrank_span_le_card (R := ℝ) ({v} : Set E)
      rw [he] at hh
      simp [E, Space, finrank_euclideanSpace] at hh
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp hm] with x hx
    intro a b _
    have hne (s : ℝ) : x + s • v ≠ 0 := by
      intro hh
      apply hx
      have hx' : x = -(s • v) := eq_neg_of_add_eq_zero_left hh
      rw [hx']
      exact Submodule.neg_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
    have hd : ContDiff ℝ (1 + 1) (fun s : ℝ => ‖x + s • v‖) := by
      apply ContDiff.norm ℝ _ hne
      fun_prop
    exact ⟨fun t _ => hd.differentiable (by decide) t, hd.deriv'.contDiffOn.absolutelyContinuousOnInterval⟩
  have hd := contDiffOn_univ.mp (h 2 le_rfl univ isOpen_univ convex_univ univ_nonempty _ hc ha)
  exact not_differentiableAt_norm_zero E (hd.differentiable (by decide) 0)
