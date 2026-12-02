import OMAStatements.S_mo_325462
import Mathlib
open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_325462.main := by
  intro f hf ⟨C, hC⟩ n μ hμ ε hε
  let ν : Measure (Set.Icc (0 : ℝ) 1) := ∑ i, μ i
  have : IsFiniteMeasure ν := by
    constructor
    simp only [ν, Measure.coe_finsetSum, Finset.sum_apply]
    exact ENNReal.sum_lt_top.mpr (fun i _ => measure_lt_top (μ i) _)
  have hfi : ∀ (m : Measure (Set.Icc (0 : ℝ) 1)), IsFiniteMeasure m → Integrable f m :=
    fun m _ => Integrable.of_bound hf.aestronglyMeasurable C
      (Filter.Eventually.of_forall (fun x => by simpa [Real.norm_eq_abs] using hC x))
  obtain ⟨g, hg, -⟩ := (hfi ν inferInstance).exists_boundedContinuous_integral_sub_le
    (half_pos hε)
  refine ⟨g.toContinuousMap, fun i => ?_⟩
  have hgi : Integrable g (μ i) := g.integrable (μ i)
  have hdi : ∀ j, Integrable (fun x => ‖f x - g x‖) (μ j) :=
    fun j => ((hfi (μ j) (hμ j)).sub (g.integrable (μ j))).norm
  have hsum : ∫ x, ‖f x - g x‖ ∂ν = ∑ j, ∫ x, ‖f x - g x‖ ∂(μ j) :=
    integral_finsetSum_measure (fun j _ => hdi j)
  have hle : ∫ x, ‖f x - g x‖ ∂(μ i) ≤ ∫ x, ‖f x - g x‖ ∂ν := by
    rw [hsum]
    exact Finset.single_le_sum (f := fun j => ∫ x, ‖f x - g x‖ ∂(μ j))
      (fun j _ => integral_nonneg (fun x => norm_nonneg _)) (Finset.mem_univ i)
  have h1 : |∫ x, g.toContinuousMap x ∂(μ i) - ∫ x, f x ∂(μ i)| ≤ ∫ x, ‖f x - g x‖ ∂(μ i) := by
    have : ∫ x, g.toContinuousMap x ∂(μ i) - ∫ x, f x ∂(μ i) = ∫ x, (g x - f x) ∂(μ i) :=
      (integral_sub hgi (hfi (μ i) (hμ i))).symm
    rw [this, ← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
    congr 1; ext x; exact norm_sub_rev _ _
  linarith
