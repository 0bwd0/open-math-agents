import OMAStatements.S_mo_371744
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_371744.main := by
  intro P _ _
  classical
  have key : ∀ A B : {A : Set P // IsAntichain (· ≤ ·) A},
      lowerClosure A.1 = lowerClosure B.1 → A.1 ⊆ B.1 := by
    intro A B hAB x hx
    have h1 : x ∈ lowerClosure B.1 := hAB ▸ subset_lowerClosure hx
    obtain ⟨y, hy, hxy⟩ := mem_lowerClosure.1 h1
    have h2 : y ∈ lowerClosure A.1 := hAB.symm ▸ subset_lowerClosure hy
    obtain ⟨z, hz, hyz⟩ := mem_lowerClosure.1 h2
    have hxz : x = z := by
      by_contra hne
      exact A.2 hx hz hne (hxy.trans hyz)
    subst hxz
    have : x = y := le_antisymm hxy hyz
    rw [this]
    exact hy
  have hinj : Function.Injective
      (fun A : {A : Set P // IsAntichain (· ≤ ·) A} => lowerClosure A.1) := by
    intro A B h
    exact Subtype.ext (Set.Subset.antisymm (key A B h) (key B A h.symm))
  have hsurj : Function.Surjective
      (fun A : {A : Set P // IsAntichain (· ≤ ·) A} => lowerClosure A.1) := by
    intro L
    refine ⟨⟨{x | Maximal (· ∈ (L : Set P)) x}, ?_⟩, ?_⟩
    · intro x hx y hy hne hxy
      exact hne (le_antisymm hxy (hx.2 hy.1 hxy))
    · ext x
      simp only [SetLike.mem_coe, mem_lowerClosure]
      constructor
      · rintro ⟨y, hy, hxy⟩
        exact L.lower hxy hy.1
      · intro hx
        obtain ⟨b, hab, hb⟩ := (Set.toFinite (L : Set P)).exists_le_maximal hx
        exact ⟨b, hb, hab⟩
  refine ⟨Equiv.ofBijective _ ⟨hinj, hsurj⟩, fun A => rfl, fun A B => ?_⟩
  show lowerClosure A.1 ≤ lowerClosure B.1 ↔ _
  rw [lowerClosure_le]
  constructor
  · intro h x hx
    exact mem_lowerClosure.1 (h hx)
  · intro h x hx
    exact mem_lowerClosure.2 (h x hx)

