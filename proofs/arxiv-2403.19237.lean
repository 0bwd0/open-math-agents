import OMAStatements.S_arxiv_2403_19237
import Mathlib

open OMA.S_arxiv_2403_19237
open MeasureTheory ENNReal

private lemma expected_dirac (a : ℝ) (f : ℝ → ℝ) :
    expected (Measure.dirac a) f = max (f a) 0 := by
  simp only [expected, lintegral_dirac]
  rw [ENNReal.toReal_ofReal']

private lemma expected_half (f : ℝ → ℝ) :
    expected (((1 : ℝ≥0∞) / 2) • Measure.dirac (0 : ℝ) +
      ((1 : ℝ≥0∞) / 2) • Measure.dirac (1 : ℝ)) f =
      (max (f 0) 0 + max (f 1) 0) / 2 := by
  simp only [expected, lintegral_add_measure, lintegral_smul_measure, lintegral_dirac, smul_eq_mul]
  rw [ENNReal.toReal_add (ENNReal.mul_ne_top (by simp) ENNReal.ofReal_ne_top)
      (ENNReal.mul_ne_top (by simp) ENNReal.ofReal_ne_top),
    ENNReal.toReal_mul, ENNReal.toReal_mul]
  have hhalf : ((1 : ℝ≥0∞) / 2).toReal = 1 / 2 := by norm_num
  rw [hhalf, ENNReal.toReal_ofReal', ENNReal.toReal_ofReal']
  ring

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2403_19237.main) := by
  intro hmain
  let P : Measure ℝ := Measure.dirac 0
  let Q : Measure ℝ := ((1 : ℝ≥0∞) / 2) • Measure.dirac (0 : ℝ) +
    ((1 : ℝ≥0∞) / 2) • Measure.dirac (1 : ℝ)
  have hP : IsProbabilityMeasure P := Measure.dirac.isProbabilityMeasure
  have hQ : IsProbabilityMeasure Q := by
    refine ⟨?_⟩
    simp [Q]
    rw [← two_mul, ENNReal.mul_inv_cancel (by simp) (by simp)]
  have hne : P ≠ Q := by
    intro heq
    have h1 : P {1} = Q {1} := by rw [heq]
    simp [P, Q] at h1
    exact ENNReal.inv_ne_zero.mpr (by simp) h1.symm
  let ψ : Rule := fun p ↦ if p.2.1 = 0 then 1 else 0
  have hψ_meas : Measurable ψ := by
    refine Measurable.ite ?_ measurable_const measurable_const
    exact (measurableSet_singleton (0 : ℝ)).preimage (measurable_fst.comp measurable_snd)
  have hψ_mem : ∀ t, ψ t ∈ Set.Icc 0 1 := by
    intro t
    by_cases h : t.2.1 = 0 <;> simp [ψ, h]
  have hbound := (hmain P Q hP hQ hne).2 ψ hψ_meas hψ_mem
  have hacc_ψ : accuracy P Q ψ = 3 / 4 := by
    simp only [accuracy, P, Q, expected_dirac, expected_half, ψ]
    norm_num
  have hacc_nn : accuracy P Q nearest = 5 / 8 := by
    simp only [accuracy, P, Q, expected_dirac, expected_half, nearest]
    norm_num
  linarith
