import OMAStatements.S_mo_303349
import Mathlib

namespace OMA.S_mo_303349

theorem solution_aux : type_of% @OMA.S_mo_303349.main := by
  let f : Cusp → ℂ := fun p => if p.1.1 = 0 then 0 else p.1.2 / p.1.1
  have hf_param : ∀ z : ℂ, f ⟨param z, z, rfl⟩ = z := fun z => by
    dsimp only [f, param]
    by_cases hz : z = 0
    · subst hz; simp
    · have hz2 : z ^ 2 ≠ 0 := pow_ne_zero 2 hz
      rw [if_neg hz2]
      field_simp [hz]
  have horigin_of_fst : ∀ p : Cusp, p.1.1 = 0 → p = origin := fun p hp => by
    obtain ⟨z, hz⟩ := p.2
    have hz2 : z ^ 2 = 0 := by
      have := congrArg Prod.fst hz
      simpa [param, hp] using this
    have hz0 : z = 0 := pow_eq_zero hz2
    apply Subtype.ext
    rw [← hz, hz0]
    simp [origin, param]
  refine ⟨f, ?_, ?_, ?_⟩
  · rw [continuous_iff_continuousAt]
    intro p
    by_cases hp : p.1.1 = 0
    · have hpo : p = origin := horigin_of_fst p hp
      subst hpo
      rw [Metric.continuousAt_iff]
      intro ε hε
      refine ⟨ε ^ 2, by positivity, fun q hq => ?_⟩
      obtain ⟨z, hz⟩ := q.2
      have hfq : f q = z := by
        have hqeq : q = ⟨param z, z, rfl⟩ := Subtype.ext hz.symm
        rw [hqeq, hf_param]
      have hfo : f origin = 0 := by simp [f, origin]
      rw [hfq, hfo, dist_zero_right]
      have hdist1 : ‖z ^ 2‖ ≤ dist q origin := by
        have h1 : dist q.1.1 (0 : ℂ) ≤ dist q.1 (0, 0) := le_max_left _ _
        have h2 : q.1.1 = z ^ 2 := by
          have := congrArg Prod.fst hz
          simpa [param] using this.symm
        rw [h2, dist_zero_right] at h1
        exact h1
      have hnorm_sq : ‖z‖ ^ 2 < ε ^ 2 := by
        rw [← norm_pow]
        exact lt_of_le_of_lt hdist1 hq
      nlinarith [norm_nonneg z]
    · have hcont : ContinuousAt (fun q : Cusp => q.1.2 / q.1.1) p :=
        (continuous_snd.comp continuous_subtype_val).continuousAt.div
          (continuous_fst.comp continuous_subtype_val).continuousAt hp
      refine hcont.congr ?_
      have hopen : IsOpen {q : Cusp | q.1.1 ≠ 0} :=
        isOpen_ne.preimage (continuous_fst.comp continuous_subtype_val)
      filter_upwards [hopen.mem_nhds hp] with q hq
      simp only [f, if_neg hq]
  · intro p hp
    have hp1 : p.1.1 ≠ 0 := fun h0 => hp (horigin_of_fst p h0)
    refine ⟨{w : ℂ × ℂ | w.1 ≠ 0}, fun w => w.2 / w.1,
      isOpen_ne.preimage continuous_fst, hp1, ?_, ?_⟩
    · exact differentiableOn_snd.div differentiableOn_fst (fun w hw => hw)
    · intro q hq
      simp only [f, if_neg hq]
  · rintro ⟨U, F, hU, h0U, hFdiff, hFeq⟩
    have hparam_cont : Continuous param :=
      (continuous_pow 2).prodMk (continuous_pow 3)
    have hnhds : param ⁻¹' U ∈ nhds (0 : ℂ) := by
      refine hparam_cont.continuousAt.preimage_mem_nhds ?_
      exact hU.mem_nhds h0U
    have hev : (fun z => F (param z)) =ᶠ[nhds 0] id := by
      filter_upwards [hnhds] with z hz
      have h1 := hFeq ⟨param z, z, rfl⟩ hz
      rw [hf_param] at h1
      exact h1
    have hd1 : HasDerivAt (fun z => F (param z)) 1 0 :=
      (hasDerivAt_id (0 : ℂ)).congr_of_eventuallyEq hev
    have hF0 : DifferentiableAt ℂ F (0, 0) :=
      hFdiff.differentiableAt (hU.mem_nhds h0U)
    have hparam_d : HasDerivAt param (0, 0) 0 := by
      have h2 : HasDerivAt (fun z : ℂ => z ^ 2) 0 0 := by
        simpa using hasDerivAt_pow 2 (0 : ℂ)
      have h3 : HasDerivAt (fun z : ℂ => z ^ 3) 0 0 := by
        simpa using hasDerivAt_pow 3 (0 : ℂ)
      exact h2.prodMk h3
    have hd0 : HasDerivAt (fun z => F (param z)) 0 0 := by
      have hcomp := hF0.hasFDerivAt.comp_hasDerivAt (0 : ℂ) hparam_d
      simpa [Function.comp_def, map_zero] using hcomp
    have h10 : (1 : ℂ) = 0 := hd1.unique hd0
    exact one_ne_zero h10

end OMA.S_mo_303349

theorem OMA.solution : type_of% @OMA.S_mo_303349.main := OMA.S_mo_303349.solution_aux
