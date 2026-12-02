import OMAStatements.S_mo_457432

open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory

theorem OMA.solution : type_of% @OMA.S_mo_457432.main := by
  intro X Y _ _ _ _ μ _
  calc
    μ.fst.prod μ.snd ≪ μ ↔ (μ.fst ⊗ₘ Kernel.const X μ.snd) ≪ (μ.fst ⊗ₘ μ.condKernel) := by
      rw [Measure.compProd_const, μ.disintegrate μ.condKernel]
    _ ↔ ∀ᵐ x ∂μ.fst, μ.snd ≪ μ.condKernel x :=
      Measure.absolutelyContinuous_compProd_right_iff
