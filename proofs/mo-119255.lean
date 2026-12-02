import OMAStatements.S_mo_119255

open OMA.S_mo_119255

theorem OMA.solution : type_of% @OMA.S_mo_119255.main := by
  rintro G H _ _ hno ⟨f, hf⟩ ⟨g, hg⟩ ⟨i, hi⟩ ⟨j, hj⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h
    have hgf := h (g.comp f) (hg.comp hf)
    exact hno.false (MulEquiv.ofBijective f
      ⟨fun _ _ he => hgf (congrArg g he), hf⟩)
  · intro h
    have hji := h (j.comp i) (hj.comp hi)
    exact hno.false (MulEquiv.ofBijective j
      ⟨hj, fun x => (by obtain ⟨y, hy⟩ := hji x; exact ⟨i y, hy⟩)⟩).symm
  · intro h
    have hfg := h (f.comp g) (hf.comp hg)
    exact hno.false (MulEquiv.ofBijective g
      ⟨fun _ _ he => hfg (congrArg f he), hg⟩).symm
  · intro h
    have hij := h (i.comp j) (hi.comp hj)
    exact hno.false (MulEquiv.ofBijective i
      ⟨hi, fun x => (by obtain ⟨y, hy⟩ := hij x; exact ⟨j y, hy⟩)⟩)
