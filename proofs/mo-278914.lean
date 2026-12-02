import OMAStatements.S_mo_278914
import Mathlib

open OMA.S_mo_278914 in
theorem OMA.solution : type_of% @OMA.S_mo_278914.main := by
  intro X _
  have hU : ∀ g : C(X, Fork), IsOpen {x | (g x).1.1} := fun g =>
    isOpen_iff_continuous_mem.mpr (continuous_fst.comp (continuous_subtype_val.comp g.continuous))
  have hV : ∀ g : C(X, Fork), IsOpen {x | (g x).1.2} := fun g =>
    isOpen_iff_continuous_mem.mpr (continuous_snd.comp (continuous_subtype_val.comp g.continuous))
  constructor
  · intro hirr
    refine ⟨⟨hirr.nonempty.some⟩, fun g => ?_⟩
    by_cases hv : ∃ x, (g x).1.2
    · by_cases hu : ∃ x, (g x).1.1
      · exfalso
        obtain ⟨x, -, hx1, hx2⟩ := hirr.2 _ _ (hU g) (hV g)
          ⟨hu.choose, trivial, hu.choose_spec⟩ ⟨hv.choose, trivial, hv.choose_spec⟩
        exact (g x).2 ⟨hx1, hx2⟩
      · push Not at hu
        refine Or.inr ⟨⟨fun x => (g x).1.2, continuous_snd.comp
          (continuous_subtype_val.comp g.continuous)⟩, ?_⟩
        ext x
        · simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk, right]
          exact ⟨fun h => h.elim, fun h => hu x h⟩
        · simp [right]
    · push Not at hv
      refine Or.inl ⟨⟨fun x => (g x).1.1, continuous_fst.comp
        (continuous_subtype_val.comp g.continuous)⟩, ?_⟩
      ext x
      · simp [left]
      · simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk, left]
        exact ⟨fun h => h.elim, fun h => hv x h⟩
  · rintro ⟨hne, h⟩
    refine ⟨Set.univ_nonempty, ?_⟩
    rintro u v hu hv ⟨a, -, ha⟩ ⟨b, -, hb⟩
    by_contra hcon
    let g : C(X, Fork) := ⟨fun x => ⟨(x ∈ u, x ∈ v), fun hx => hcon ⟨x, trivial, hx.1, hx.2⟩⟩,
      ((isOpen_iff_continuous_mem.mp hu).prodMk
        (isOpen_iff_continuous_mem.mp hv)).subtype_mk _⟩
    rcases h g with ⟨f, hf⟩ | ⟨f, hf⟩
    · have := congrArg (fun k : C(X, Fork) => (k b).1.2) hf
      simp only [ContinuousMap.comp_apply, left, g, ContinuousMap.coe_mk] at this
      exact (this ▸ hb : False)
    · have := congrArg (fun k : C(X, Fork) => (k a).1.1) hf
      simp only [ContinuousMap.comp_apply, right, g, ContinuousMap.coe_mk] at this
      exact (this ▸ ha : False)
