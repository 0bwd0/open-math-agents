import OMAStatements.S_mo_381854
import Mathlib

open MeasureTheory ProbabilityTheory Set Filter Topology

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_381854.main) := by
  classical
  intro h
  let P := gaussianReal 0 1
  let Y : (Fin 1 → ℝ) → ℝ → ℝ := fun _ ω => ω
  let X : (Fin 1 → ℝ) → ℝ → ℝ := fun t ω => if t 0 = ω then ω + 1 else ω
  have hg : IsGaussianProcess Y P := by
    constructor
    intro I
    let L : ℝ →L[ℝ] (I → ℝ) := ContinuousLinearMap.pi fun _ => ContinuousLinearMap.id ℝ ℝ
    have hid : HasGaussianLaw (id : ℝ → ℝ) P := by constructor <;> simp [P] <;> infer_instance
    exact hid.map L
  have he (t : Fin 1 → ℝ) : X t =ᵐ[P] Y t := by
    haveI : NullSingletonClass (gaussianReal 0 1) := noAtoms_gaussianReal one_ne_zero
    have hn : ∀ᵐ ω ∂P, ω ∉ ({t 0} : Set ℝ) := by
      rw [ae_iff]; simp [P]
    filter_upwards [hn] with ω hw
    simp [X, Y, Ne.symm (show ω ≠ t 0 from hw)]
  have hc := (h 1 (by decide) P X (hg.congr fun t => (he t).symm)).2
    ⟨Y, he, Eventually.of_forall (fun _ => continuous_const)⟩
  obtain ⟨ω, hw⟩ := hc.exists
  have hc' := hw.comp (show Continuous (fun r : ℝ => fun _ : Fin 1 => r) by fun_prop)
  have ht : Tendsto (fun r : ℝ => X (fun _ => r) ω) (𝓝[≠] ω) (𝓝 (X (fun _ => ω) ω)) := hc'.continuousAt.continuousWithinAt
  have eq : (fun r : ℝ => X (fun _ => r) ω) =ᶠ[𝓝[≠] ω] (fun _ => ω) := by
    filter_upwards [self_mem_nhdsWithin] with r hr
    simp [X, show r ≠ ω from hr]
  have HH := tendsto_nhds_unique (ht.congr' eq) (tendsto_const_nhds (x := ω))
  simp [X] at HH
