import OMAStatements.S_mo_460068
import Mathlib
open MeasureTheory OMA.S_mo_460068
open scoped ENNReal ContDiff
private lemma shiftD (t : E → ℂ) (ht : ContDiff ℝ ∞ t) (a x : E) (i : Fin 3) :
    partialD i (fun z => t (z + a)) x = partialD i t (x+a) := by
  have h := (ht.differentiable (by simp)).differentiableAt.hasFDerivAt.comp x ((hasFDerivAt_id x).add_const a)
  simpa [partialD, Function.comp_def] using congrArg (fun L : E →L[ℝ] ℂ => L (EuclideanSpace.single i 1)) h.fderiv
private lemma shiftH {u g} (h : HOne u g) (a : E) : HOne (fun x => u (x+a)) (fun i x => g i (x+a)) := by
  have mp := measurePreserving_add_right (volume : Measure E) a
  refine ⟨h.1.comp mp.measurable, h.2.1.comp_measurePreserving mp, fun i => ⟨(h.2.2 i).1.comp mp.measurable, (h.2.2 i).2.1.comp_measurePreserving mp, ?_⟩⟩
  intro t ht hc
  let s := fun x : E => t (x + -a)
  have hs : ContDiff ℝ ∞ s := ht.comp (contDiff_id.add contDiff_const)
  have cs : HasCompactSupport s := hc.comp_homeomorph (Homeomorph.addRight (-a))
  have eqn := (h.2.2 i).2.2 s hs cs
  rw [← integral_add_right_eq_self (fun x => u x * partialD i s x) a, ← integral_add_right_eq_self (fun x => g i x * s x) a] at eqn
  simpa [s, shiftD t ht, add_neg_cancel_right] using eqn

theorem OMA.solution : type_of% @OMA.S_mo_460068.main := by
  intro K H u g h
  have centers (a : E) : (∫⁻ x, kernel u a x) ≤ K * ∫⁻ x, density g x := by
    have b := H _ _ (shiftH h a)
    rw [← lintegral_add_right_eq_self (fun x => kernel u a x) a, ← lintegral_add_right_eq_self (fun x => density g x) a]
    simpa [kernel, density] using b
  refine ⟨centers, ?_⟩
  intro v hv _
  have mk (a : E) : Measurable (kernel u a) := by
    have hn : Measurable (fun x : E => ‖u x‖ₑ ^ 2) := h.1.enorm.pow_const 2
    have hd : Measurable (fun x : E => ‖x - a‖ₑ ^ 2) := by fun_prop
    exact hn.div hd
  have md : Measurable (density g) := by
    unfold density
    apply Finset.measurable_fun_sum
    intro i _
    exact ((h.2.2 i).1.enorm).pow_const 2
  have mleft : Measurable (fun p : E × E => kernel u p.2 p.1 * ‖v p.2‖ₑ ^ 2) := by
    have hn : Measurable (fun p : E × E => ‖u p.1‖ₑ ^ 2) := (h.1.comp measurable_fst).enorm.pow_const 2
    have hd : Measurable (fun p : E × E => ‖p.1 - p.2‖ₑ ^ 2) := by fun_prop
    exact (hn.div hd).mul ((hv.comp measurable_snd).enorm.pow_const 2)
  have mright : Measurable (fun p : E × E => density g p.1 * ‖v p.2‖ₑ ^ 2) := (md.comp measurable_fst).mul ((hv.comp measurable_snd).enorm.pow_const 2)
  rw [Measure.volume_eq_prod E E]
  rw [lintegral_prod_symm _ mleft.aemeasurable, lintegral_prod_symm _ mright.aemeasurable]
  rw [← lintegral_const_mul' (K : ℝ≥0∞) _ ENNReal.coe_ne_top]
  apply lintegral_mono
  intro a
  change (∫⁻ x, kernel u a x * ‖v a‖ₑ ^ 2) ≤ (K : ℝ≥0∞) * ∫⁻ x, density g x * ‖v a‖ₑ ^ 2
  rw [lintegral_mul_const _ (mk a), lintegral_mul_const _ md, ← mul_assoc]
  exact mul_le_mul_left (centers a) _
