import OMAStatements.S_mo_150760
import Mathlib
open MeasureTheory Set ProbabilityTheory
open scoped ENNReal
namespace MarkovExample
noncomputable def s (μ : FiniteMeasure ℝ) : FiniteMeasure ℝ :=
  ⟨(μ : Measure ℝ).singularPart volume, inferInstance⟩
noncomputable def d (x : ℝ) : FiniteMeasure ℝ := ⟨Measure.dirac x, inferInstance⟩
noncomputable def T (μ : FiniteMeasure ℝ) : FiniteMeasure ℝ :=
  s μ + (μ.mass - (s μ).mass) • d 0
private theorem sa (μ ν : FiniteMeasure ℝ) : s (μ+ν) = s μ + s ν := by
  apply Subtype.ext
  exact Measure.singularPart_add _ _ _
private theorem ss (r : NNReal) (μ : FiniteMeasure ℝ) : s (r • μ) = r • s μ := by
  apply Subtype.ext
  exact Measure.singularPart_smul _ _ _
private theorem sle (μ : FiniteMeasure ℝ) : (s μ).mass ≤ μ.mass :=
  ENNReal.toNNReal_mono (measure_ne_top _ _) (Measure.singularPart_le (μ : Measure ℝ) volume univ)
private theorem ma (μ ν : FiniteMeasure ℝ) : (μ + ν).mass = μ.mass + ν.mass :=
  ENNReal.toNNReal_add (measure_ne_top (μ : Measure ℝ) univ) (measure_ne_top (ν : Measure ℝ) univ)
private theorem ms (r : NNReal) (μ : FiniteMeasure ℝ) : (r • μ).mass = r * μ.mass := by
  change ((r : ℝ≥0∞) * (μ : Measure ℝ) univ).toNNReal = _
  rw [ENNReal.toNNReal_mul, ENNReal.toNNReal_coe]
  rfl
private theorem dm (x : ℝ) : (d x).mass = 1 := by
  change ((Measure.dirac x) univ).toNNReal = 1
  simp
end MarkovExample
open MarkovExample
theorem OMA.solution : type_of% @OMA.S_mo_150760.main := by
  refine ⟨ℝ, inferInstance, T, ?_, ?_, ?_, ?_⟩
  · intro μ ν
    have h : μ.mass + ν.mass - ((s μ).mass + (s ν).mass) = (μ.mass - (s μ).mass) + (ν.mass - (s ν).mass) := by
      rw [← tsub_tsub, ← tsub_add_eq_add_tsub (sle μ), add_tsub_assoc_of_le (sle ν)]
    simp only [T, sa, ma, h, add_smul]
    ac_rfl
  · intro r μ
    simp [T, ss, ms, smul_add, smul_smul, mul_tsub]
  · intro μ
    simp only [T, ma, ms, dm, mul_one, add_tsub_cancel_of_le (sle μ)]
  · rintro ⟨K, _, hk⟩
    have hdir (x : ℝ) : s (d x) = d x := by
      apply Subtype.ext
      exact Measure.singularPart_eq_self.mpr (mutuallySingular_dirac x volume)
    have hK : (⇑K : ℝ → Measure ℝ) = Measure.dirac := by
      funext x
      have H := hk (d x)
      rw [show T (d x) = d x by simp [T, hdir], show ((d x : FiniteMeasure ℝ) : Measure ℝ) = Measure.dirac x from rfl, Measure.dirac_bind K.measurable] at H
      exact H.symm
    let μ : FiniteMeasure ℝ := ⟨volume.restrict (Icc 1 2), inferInstance⟩
    have hz : s μ = 0 := by
      apply Subtype.ext
      apply (Measure.singularPart_eq_zero _ _).mpr
      exact Measure.restrict_le_self.absolutelyContinuous
    have H := hk μ
    rw [hK, Measure.bind_dirac, show T μ = μ.mass • d 0 by simp [T, hz, FiniteMeasure.zero_mass]] at H
    have H' := congrArg (fun m : Measure ℝ => m (Icc 1 2)) H
    change μ.mass • (Measure.dirac (0 : ℝ) (Icc 1 2)) = volume.restrict (Icc (1:ℝ) 2) (Icc 1 2) at H'
    norm_num [Measure.dirac_apply' _ measurableSet_Icc, Measure.restrict_apply, measurableSet_Icc, Real.volume_Icc, Set.indicator] at H'
