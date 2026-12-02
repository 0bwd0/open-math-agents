import OMAStatements.S_mo_199015
import Mathlib

namespace W200c
open Filter TopologicalSpace UniformSpace Topology OMA.S_mo_199015
open scoped InnerProductSpace

theorem lemA (𝕜 E : Type*) [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    (u : ℕ → E) (hu : InnerCauchy 𝕜 u) :
    ∃ f : E →L[𝕜] 𝕜, ∀ x, innerLimit 𝕜 u x = f x := by
  have hc : CauchySeq u := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := hu ε hε
    refine ⟨N, fun m hm n hn => ?_⟩
    rw [dist_eq_norm, norm_eq_sqrt_re_inner (𝕜 := 𝕜)]
    exact hN m hm n hn
  have hc' : CauchySeq (fun n => (u n : Completion E)) :=
    (Completion.uniformContinuous_coe E).comp_cauchySeq hc
  obtain ⟨ξ, hξ⟩ := cauchySeq_tendsto_of_complete hc'
  refine ⟨(innerSL 𝕜 ξ).comp (Completion.toComplL : E →L[𝕜] Completion E), fun x => ?_⟩
  have h1 := Filter.Tendsto.inner (𝕜 := 𝕜) hξ (tendsto_const_nhds (x := (x : Completion E)))
  simp only [Completion.inner_coe] at h1
  exact h1.limUnder_eq

theorem lemB (𝕜 E : Type*) [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    (f : E →L[𝕜] 𝕜) :
    ∃ u : ℕ → E, InnerCauchy 𝕜 u ∧ ∀ x, f x = innerLimit 𝕜 u x := by
  have hd : DenseRange (Completion.toComplL : E →L[𝕜] Completion E) := Completion.denseRange_coe
  have hi : IsUniformInducing (Completion.toComplL : E →L[𝕜] Completion E) :=
    Completion.isUniformInducing_coe E
  have hF : ∀ x : E, (f.extend (Completion.toComplL : E →L[𝕜] Completion E)) (x : Completion E)
      = f x := fun x => ContinuousLinearMap.extend_eq f hd hi x
  have hξ : ∀ y : Completion E, ⟪(InnerProductSpace.toDual 𝕜 (Completion E)).symm
      (f.extend (Completion.toComplL : E →L[𝕜] Completion E)), y⟫_𝕜
      = (f.extend (Completion.toComplL : E →L[𝕜] Completion E)) y :=
    fun y => InnerProductSpace.toDual_symm_apply
  generalize (InnerProductSpace.toDual 𝕜 (Completion E)).symm
      (f.extend (Completion.toComplL : E →L[𝕜] Completion E)) = ξ at hξ
  obtain ⟨u, hu⟩ : ∃ u : ℕ → E, Tendsto (fun n => (u n : Completion E)) atTop (𝓝 ξ) := by
    have : ξ ∈ closure (Set.range ((↑) : E → Completion E)) := Completion.denseRange_coe ξ
    obtain ⟨v, hv, hv2⟩ := mem_closure_iff_seq_limit.1 this
    choose u hu using hv
    refine ⟨u, ?_⟩
    have : (fun n => (u n : Completion E)) = v := funext hu
    rw [this]
    exact hv2
  refine ⟨u, ?_, ?_⟩
  · intro ε hε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hu.cauchySeq ε hε
    refine ⟨N, fun m hm n hn => ?_⟩
    have := hN m hm n hn
    rw [Completion.dist_eq, dist_eq_norm, norm_eq_sqrt_re_inner (𝕜 := 𝕜)] at this
    exact this
  · intro x
    have h1 := Filter.Tendsto.inner (𝕜 := 𝕜) hu (tendsto_const_nhds (x := (x : Completion E)))
    rw [hξ, hF] at h1
    simp only [Completion.inner_coe] at h1
    exact h1.limUnder_eq.symm

theorem weak_eq (𝕜 E : Type*) [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] :
    (inferInstance : TopologicalSpace (WeakSpace 𝕜 E)) =
      ⨅ f : E →L[𝕜] 𝕜, induced (fun x : E => f x) inferInstance := by
  change TopologicalSpace.induced (fun (x : E) (f : E →L[𝕜] 𝕜) => f x) Pi.topologicalSpace = _
  rw [Pi.topologicalSpace, induced_iInf]
  simp only [induced_compose]
  rfl

end W200c

open Filter TopologicalSpace OMA.S_mo_199015 in
theorem OMA.solution : type_of% @OMA.S_mo_199015.main := by
  intro 𝕜 E _ _ _
  rw [W200c.weak_eq]
  apply le_antisymm
  · refine le_iInf fun u => ?_
    obtain ⟨f, hf⟩ := W200c.lemA 𝕜 E u.val u.property
    have : innerLimit 𝕜 u.val = fun x : E => f x := funext hf
    rw [this]
    exact iInf_le (fun f : E →L[𝕜] 𝕜 => induced (fun x : E => f x) inferInstance) f
  · refine le_iInf fun f => ?_
    obtain ⟨u, hu, h⟩ := W200c.lemB 𝕜 E f
    have : (fun x : E => f x) = innerLimit 𝕜 u := funext h
    rw [this]
    exact iInf_le (fun u : {u : ℕ → E // InnerCauchy 𝕜 u} =>
      induced (innerLimit 𝕜 u.val) inferInstance) ⟨u, hu⟩
