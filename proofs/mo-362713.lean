import OMAStatements.S_mo_362713

open MeasureTheory Set
open scoped Topology

namespace HittingGenerator

theorem killed_derivative {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (u one : E) (Qone Qu : ℝ → E)
    (hcont : Continuous Qone) (h0 : Qone 0 = one)
    (h : ∀ t ≥ 0, Qu t = Real.exp (-t) •
      (u - ∫ s in (0 : ℝ)..t, Real.exp s • Qone s)) :
    HasDerivWithinAt Qu (-u - one) (Ici 0) 0 := by
  have hg : Continuous (fun s : ℝ => Real.exp s • Qone s) :=
    Real.continuous_exp.smul hcont
  have hd : HasDerivAt (fun t => ∫ s in (0 : ℝ)..t, Real.exp s • Qone s) one 0 := by
    have H := intervalIntegral.integral_hasDerivAt_right
      (hg.intervalIntegrable 0 0) hg.stronglyMeasurable.stronglyMeasurableAtFilter
      hg.continuousAt
    simpa [h0] using H
  have he : HasDerivAt (fun t : ℝ => Real.exp (-t)) (-1) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).neg.exp
  have hinner := (hasDerivAt_const (0 : ℝ) u).sub hd
  have hh : HasDerivAt
      (fun t : ℝ => Real.exp (-t) • (u - ∫ s in (0 : ℝ)..t, Real.exp s • Qone s))
      (-u - one) 0 := by
    convert he.smul hinner using 1
    · funext t
      rfl
    · simp [Pi.sub_apply, sub_eq_add_neg, add_comm]
  exact hh.hasDerivWithinAt.congr_of_mem (fun t ht => h t ht) (by simp : (0 : ℝ) ∈ Ici 0)

theorem conserved_mean_obstruction {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u : E) (L : E →L[ℝ] ℝ) (T : ℝ → E)
    (hmean : 0 < L u)
    (hpreserve : ∀ t ≥ 0, L (T t) = L u) :
    ¬ HasDerivWithinAt T (-u) (Ici 0) 0 := by
  intro hd
  have hLd : HasDerivWithinAt (fun t => L (T t)) (L (-u)) (Ici 0) 0 :=
    L.hasFDerivAt.comp_hasDerivWithinAt 0 hd
  have hC : HasDerivWithinAt (fun t => L (T t)) 0 (Ici 0) 0 :=
    (hasDerivAt_const (0 : ℝ) (L u)).hasDerivWithinAt.congr_of_mem
      (fun t ht => hpreserve t ht) (by simp : (0 : ℝ) ∈ Ici 0)
  have heq := (hLd.derivWithin (uniqueDiffWithinAt_Ici 0)).symm.trans
    (hC.derivWithin (uniqueDiffWithinAt_Ici 0))
  rw [map_neg] at heq
  exact (ne_of_gt hmean) (neg_eq_zero.mp heq)

end HittingGenerator

theorem OMA.solution : type_of% @OMA.S_mo_362713.main := by
  constructor
  · intro E _ _ _ u one Qone Qu hc h0 h
    exact HittingGenerator.killed_derivative u one Qone Qu hc h0 h
  · intro E _ _ u L T hm hp
    exact HittingGenerator.conserved_mean_obstruction u L T hm hp
