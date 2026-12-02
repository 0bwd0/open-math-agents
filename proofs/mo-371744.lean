import OMAStatements.S_mo_371744

open Set

theorem OMA.solution : type_of% @OMA.S_mo_371744.main := by
  intro P _ _
  let toLower (A : {A : Set P // IsAntichain (· ≤ ·) A}) := lowerClosure A.val
  have hinj : Function.Injective toLower := by
    intro A B h
    change lowerClosure A.val = lowerClosure B.val at h
    apply Subtype.ext
    ext x
    rw [← A.property.maximal_mem_lowerClosure_iff_mem, h, B.property.maximal_mem_lowerClosure_iff_mem]
  have hsurj : Function.Surjective toLower := by
    intro D
    let A := {x : P | Maximal (· ∈ D) x}
    refine ⟨⟨A, setOfPred_maximal_antichain _⟩, ?_⟩
    ext x
    change (∃ y ∈ A, x ≤ y) ↔ x ∈ D
    constructor
    · rintro ⟨y, hy, hxy⟩
      exact D.lower hxy hy.prop
    · intro hx
      obtain ⟨y, hxy, hy⟩ := (Set.toFinite (D : Set P)).exists_le_maximal hx
      exact ⟨y, hy, hxy⟩
  refine ⟨Equiv.ofBijective toLower ⟨hinj, hsurj⟩, fun _ => rfl, ?_⟩
  intro A B
  change lowerClosure A.val ≤ lowerClosure B.val ↔ _
  constructor
  · intro h x hx
    exact h (show x ∈ lowerClosure A.val from ⟨x, hx, le_rfl⟩)
  · intro h x hx
    obtain ⟨a, ha, hxa⟩ := hx
    obtain ⟨b, hb, hab⟩ := h a ha
    exact ⟨b, hb, hxa.trans hab⟩
