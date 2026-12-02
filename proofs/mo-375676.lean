import OMAStatements.S_mo_375676
import Mathlib

open MeasureTheory ZeroAtInfty Filter Topology

theorem OMA.solution : type_of% @OMA.S_mo_375676.main := by
  intro n Ω _
  let E := EuclideanSpace ℝ (Fin n)
  let K := OnePoint E
  have : SecondCountableTopology K :=
    (onePointEquivSphereOfFinrankEq (V := E) (ι := Fin (n + 1)) (by simp [E])).secondCountableTopology
  let Φ : C(K, ℝ) →+ C₀(E, ℝ) :=
    { toFun := fun g =>
        { toFun := fun x => g (x : K) - g OnePoint.infty
          continuous_toFun := (g.continuous.comp OnePoint.continuous_coe).sub continuous_const
          zero_at_infty' := by
            have h1 : Tendsto (fun x : E => g (x : K)) (cocompact E) (𝓝 (g OnePoint.infty)) := by
              rw [← coclosedCompact_eq_cocompact]
              exact (g.continuous.tendsto _).comp OnePoint.tendsto_coe_infty
            simpa using h1.sub_const (g OnePoint.infty) }
      map_zero' := by ext x; simp
      map_add' := by intro g h; ext x; simp; ring }
  have hbound : ∀ g, ‖Φ g‖ ≤ 2 * ‖g‖ := by
    intro g
    rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
    refine BoundedContinuousFunction.norm_le (by positivity) |>.2 ?_
    intro x
    change ‖g (x : K) - g OnePoint.infty‖ ≤ 2 * ‖g‖
    calc ‖g (x : K) - g OnePoint.infty‖ ≤ ‖g (x : K)‖ + ‖g OnePoint.infty‖ := norm_sub_le _ _
      _ ≤ ‖g‖ + ‖g‖ := add_le_add (g.norm_coe_le_norm _) (g.norm_coe_le_norm _)
      _ = 2 * ‖g‖ := by ring
  have hcont : Continuous Φ := AddMonoidHomClass.continuous_of_bound Φ 2 hbound
  have hsurj : Function.Surjective Φ := by
    intro f
    refine ⟨OnePoint.continuousMapMk (f : C(E, ℝ)) 0 ?_, ?_⟩
    · rw [coclosedCompact_eq_cocompact]
      exact f.zero_at_infty'
    · ext x
      simp [Φ, OnePoint.continuousMapMk]
  have : TopologicalSpace.SeparableSpace C₀(E, ℝ) := hsurj.denseRange.separableSpace hcont
  have : IsSeparable (volume.restrict Ω) := inferInstance
  have : Fact ((1 : ENNReal) ≠ ⊤) := ⟨ENNReal.one_ne_top⟩
  have : SecondCountableTopology (Lp C₀(E, ℝ) 1 (volume.restrict Ω)) := inferInstance
  infer_instance
