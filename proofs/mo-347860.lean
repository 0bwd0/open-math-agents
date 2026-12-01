import OMAStatements.S_mo_347860
import Mathlib
open TopologicalSpace OMA.S_mo_347860
 theorem OMA.solution : type_of% @OMA.S_mo_347860.main := by
  classical
  intro X _ S U p
  let c : Set (Opens X) := {A | ∃ h : A ≤ U, ∃ t, p.mem A h t}
  let V := sSup c
  have vu : V ≤ U := sSup_le fun A ha => ha.choose
  have sub : ∀ A ∈ c, A ≤ V := fun _ ha => le_sSup ha
  let f : ∀ A, A ∈ c → S.F A := fun A ha => ha.choose_spec.choose
  have fm : ∀ A (ha : A ∈ c), p.mem A ha.choose (f A ha) := fun A ha => ha.choose_spec.choose_spec
  have cov : ∀ x ∈ V, ∃ A ∈ c, x ∈ A := by
    intro x hx
    simpa [V, Opens.mem_sSup] using hx
  obtain ⟨t, ht, _⟩ := S.glue c sub cov f (by
    intro A a B b
    exact p.single _ (p.down inf_le_left _ (fm A a)) (p.down inf_le_right _ (fm B b)))
  have tm : p.mem V vu t := p.local_mem vu t (by
    intro x hx
    obtain ⟨A, a, ax⟩ := cov x hx
    exact ⟨A, sub A a, ax, ht A a ▸ fm A a⟩)
  refine ⟨⟨⟨V, vu⟩, t⟩, ?_, ?_⟩
  · intro A h s
    constructor
    · intro hs
      have a : A ∈ c := ⟨h, s, hs⟩
      exact ⟨sub A a, p.single h hs (p.down (sub A a) vu tm)⟩
    · rintro ⟨k, rfl⟩
      exact p.down k vu tm
  · rintro ⟨⟨W, wu⟩, w⟩ hw
    have wm : p.mem W wu w := (hw W wu w).2 ⟨le_rfl, (S.ident w).symm⟩
    obtain ⟨vw, eq⟩ := (hw V vu t).1 tm
    have e : W = V := le_antisymm (sub W ⟨wu, w, wm⟩) vw
    subst W
    have ew : t = w := eq.trans (S.ident w)
    cases ew
    rfl
