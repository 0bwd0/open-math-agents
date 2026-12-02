import OMAStatements.S_mo_380342

open MeasureTheory Set

theorem OMA.solution : type_of% @OMA.S_mo_380342.main := by
  intro L r hr hL
  have h : {x : ℝ | x ∈ Ioo 0 L ∧ min |x| |x-L| < r} = Ioo 0 r ∪ Ioo (L-r) L := by
    ext x
    simp only [mem_setOf_eq,mem_union,mem_Ioo,min_lt_iff]
    constructor
    · rintro ⟨⟨hx,hx'⟩,hl|hr'⟩
      · rw [abs_of_pos hx] at hl
        exact Or.inl ⟨hx,hl⟩
      · rw [abs_of_neg (sub_neg.mpr hx')] at hr'
        exact Or.inr ⟨by linarith,hx'⟩
    · rintro (⟨h₀,h₁⟩|⟨h₀,h₁⟩)
      · refine ⟨⟨h₀,by linarith⟩,Or.inl ?_⟩
        rwa [abs_of_pos h₀]
      · refine ⟨⟨by linarith,h₁⟩,Or.inr ?_⟩
        rw [abs_of_neg (sub_neg.mpr h₁)]
        linarith
  have hd : Disjoint (Ioo 0 r) (Ioo (L-r) L) := by
    rw [Set.disjoint_left]
    rintro x ⟨hx,hx'⟩ ⟨hy,hy'⟩
    linarith
  rw [h,measure_union hd measurableSet_Ioo,Real.volume_Ioo,Real.volume_Ioo]
  rw [sub_zero,show L-(L-r)=r by ring,← ENNReal.ofReal_add hr hr]
  congr 1
  ring
