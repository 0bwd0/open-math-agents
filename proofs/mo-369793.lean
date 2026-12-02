import OMAStatements.S_mo_369793

open OMA.S_mo_369793

theorem OMA.solution : type_of% @OMA.S_mo_369793.main := by
  intro X Y f g s
  rcases s with ⟨⟨x,y⟩,⟨x',y'⟩⟩
  constructor
  · intro h
    have h₂ := congrArg Prod.snd h
    have h₁ := congrArg Prod.fst h
    change (x,y) = (x',y') at h₂
    change (f x y, g x' y') = (x,y) at h₁
    exact ⟨h₂.symm, congrArg Prod.fst h₁,
      (congrArg (fun p : X × Y => g p.1 p.2) h₂).trans (congrArg Prod.snd h₁)⟩
  · rintro ⟨he, hf, hg⟩
    change (x',y') = (x,y) at he
    have hx := congrArg Prod.fst he
    have hy := congrArg Prod.snd he
    dsimp at hx hy
    subst x'
    subst y'
    simp [step, hf, hg]
