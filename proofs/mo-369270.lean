import OMAStatements.S_mo_369270
import Mathlib
open OMA.S_mo_369270
private theorem generic {P : Type*} [PartialOrder P] (L R : Arrows P)
    (fac : ∀ a b, a ≤ b → ∃ m, a ≤ m ∧ m ≤ b ∧ L a m ∧ R m b)
    (orth : ∀ a b c d, a ≤ b → c ≤ d → L a b → R c d → lifts a b c d) : wfs L R := by
  refine ⟨fac, ?_, ?_⟩
  · intro a b hab
    constructor
    · intro h c d hcd hr
      exact orth a b c d hab hcd h hr
    · intro h
      obtain ⟨m, ham, hmb, hl, hr⟩ := fac a b hab
      have e := le_antisymm hmb (h m b hmb hr ham le_rfl)
      simpa [e] using hl
  · intro c d hcd
    constructor
    · intro h a b hab hl
      exact orth a b c d hab hcd hl h
    · intro h
      obtain ⟨m, hcm, hmd, hl, hr⟩ := fac c d hcd
      have e := le_antisymm (h c m hcm hl le_rfl hmd) hcm
      simpa [e] using hr

theorem OMA.solution : type_of% @OMA.S_mo_369270.main := by
  intro A B _ _
  constructor
  · apply generic
    · intro a b h
      exact ⟨(b.1,a.2), ⟨h.1,le_rfl⟩, ⟨le_rfl,h.2⟩, rfl,rfl⟩
    · intro a b c d _ _ (hl : a.2 = b.2) (hr : c.1 = d.1) u v
      exact ⟨hr.symm ▸ v.1, hl ▸ u.2⟩
  · have ort : ∀ a b c d : A × B, a ≤ b → c ≤ d → vert A B a b → horiz A B c d → lifts a b c d := by
      intro a b c d _ _ (hl : a.1 = b.1) (hr : c.2 = d.2) u v
      exact ⟨hl ▸ u.1, hr.symm ▸ v.2⟩
    constructor
    · apply generic _ _ _ ort
      intro a b h
      exact ⟨(a.1,b.2), ⟨le_rfl,h.2⟩, ⟨h.1,le_rfl⟩, rfl,rfl⟩
    · intro a b c d h k l r u v
      exact ⟨ort a b c d h k l r u v, trivial, fun _ _ => Subsingleton.elim _ _⟩
