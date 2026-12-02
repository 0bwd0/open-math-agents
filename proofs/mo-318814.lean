import OMAStatements.S_mo_318814
import Mathlib

open MeasureTheory ProbabilityTheory in
open scoped NNReal in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_318814.main) := by
  intro h
  let X : ℝ≥0 → PUnit → ℝ := fun _ _ => 0
  let Y : ℝ≥0 → PUnit → ℝ := fun t _ => if t = 0 then 1 else 0
  let μ : Measure PUnit := Measure.dirac PUnit.unit
  have hzero : ∀ᵐ t ∂(volume : Measure ℝ), t ≠ 0 := by
    rw [ae_iff]
    simp
  have hae : ∀ (s T : ℝ≥0) (k : ℕ) (ω : PUnit),
      (fun t : ℝ => (Y (Real.toNNReal t) ω) ^ k) =ᵐ[volume.restrict (Set.Icc (s : ℝ) (T : ℝ))]
        (fun t : ℝ => (X (Real.toNNReal t) ω) ^ k) := by
    intro s T k ω
    filter_upwards [ae_restrict_mem measurableSet_Icc, ae_restrict_of_ae hzero] with t ht ht0
    have hpos : 0 < t := lt_of_le_of_ne (le_trans s.2 ht.1) (Ne.symm ht0)
    have : Real.toNNReal t ≠ 0 := by
      simpa [Real.toNNReal_eq_zero, not_le] using hpos
    simp [X, Y, this]
  have hPI : ∀ (s T : ℝ≥0) (k : ℕ),
      OMA.S_mo_318814.powerIntegral Y s T k = OMA.S_mo_318814.powerIntegral X s T k := by
    intro s T k
    funext ω
    exact integral_congr_ae (hae s T k ω)
  have hX : OMA.S_mo_318814.momentsExist μ X := by
    intro s T _ k
    refine ⟨ae_of_all _ fun ω => ?_, ?_⟩
    · show IntegrableOn (fun _ : ℝ => (0 : ℝ) ^ k) (Set.Icc (s : ℝ) (T : ℝ)) volume
      exact integrableOn_const measure_Icc_lt_top.ne
    · have : OMA.S_mo_318814.powerIntegral X s T k =
          fun _ => OMA.S_mo_318814.powerIntegral X s T k PUnit.unit := rfl
      rw [this]
      exact integrable_const _
  have hY : OMA.S_mo_318814.momentsExist μ Y := by
    intro s T hsT k
    refine ⟨ae_of_all _ fun ω => ?_, ?_⟩
    · have hc : IntegrableOn (fun _ : ℝ => (0 : ℝ) ^ k) (Set.Icc (s : ℝ) (T : ℝ)) volume :=
        integrableOn_const measure_Icc_lt_top.ne
      exact hc.congr_fun_ae (hae s T k ω).symm
    · rw [hPI]
      exact (hX s T hsT k).2
  have key := h PUnit μ ⊤ ⊤ X Y le_rfl ⟨le_top⟩
    (fun t N _ => MeasurableSpace.measurableSet_top) (fun t => measurable_const)
    (fun t => measurable_const) hX hY
    (fun s T _ k => by rw [hPI]) 0
  have hne : (ae μ).NeBot := ae_neBot.2 (by simp [μ])
  obtain ⟨ω, hω⟩ := key.exists
  simp [X, Y] at hω

