import OMAStatements.S_arxiv_2403_19237
import Mathlib

open MeasureTheory ENNReal in
theorem OMA.eP_2403 (c : ℝ) (f : ℝ → ℝ) :
    OMA.S_arxiv_2403_19237.expected (Measure.dirac c) f = max (f c) 0 := by
  unfold OMA.S_arxiv_2403_19237.expected
  rw [lintegral_dirac, ENNReal.toReal_ofReal']

open MeasureTheory ENNReal in
theorem OMA.eQ_2403 (f : ℝ → ℝ) :
    OMA.S_arxiv_2403_19237.expected
      ((2⁻¹ : ℝ≥0∞) • (Measure.dirac (-1 : ℝ) + Measure.dirac 1)) f =
      (max (f (-1)) 0 + max (f 1) 0) / 2 := by
  unfold OMA.S_arxiv_2403_19237.expected
  rw [lintegral_smul_measure, lintegral_add_measure, lintegral_dirac, lintegral_dirac, smul_eq_mul,
    ENNReal.toReal_mul, ENNReal.toReal_add ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal', ENNReal.toReal_ofReal', ENNReal.toReal_inv]
  simp
  ring

open MeasureTheory ENNReal in
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2403_19237.main) := by
  intro h
  let Q : Measure ℝ := (2⁻¹ : ℝ≥0∞) • (Measure.dirac (-1 : ℝ) + Measure.dirac 1)
  have hQ : IsProbabilityMeasure Q := by
    constructor
    simp only [Q, Measure.smul_apply, Measure.add_apply, measure_univ, smul_eq_mul]
    rw [one_add_one_eq_two, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top]
  have hPQ : Measure.dirac (0 : ℝ) ≠ Q := by
    intro he
    have h1 := congrArg (fun μ : Measure ℝ => μ {0}) he
    simp [Q] at h1
  let ψ : OMA.S_arxiv_2403_19237.Rule := fun t => if t.2.1 = 0 then 1 else 0
  have hψm : Measurable ψ := by
    apply Measurable.ite _ measurable_const measurable_const
    exact measurable_snd.fst (measurableSet_singleton 0)
  have hψ : ∀ t, ψ t ∈ Set.Icc (0 : ℝ) 1 := by
    intro t
    simp only [ψ]
    split_ifs <;> norm_num
  have := (h (Measure.dirac 0) Q inferInstance hQ hPQ).2 ψ hψm hψ
  revert this
  simp only [OMA.S_arxiv_2403_19237.accuracy, Q, OMA.eP_2403, OMA.eQ_2403, ψ,
    OMA.S_arxiv_2403_19237.nearest]
  norm_num
