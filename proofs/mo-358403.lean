import OMAStatements.S_mo_358403
import Mathlib

open Set

theorem OMA.solution : type_of% @OMA.S_mo_358403.main := by
  intro E F G tE tF tG hG i f hinj hi hf
  have upgrade (K : Set F) (hK : IsCompact K) (hr : range f ⊆ K) : Continuous f := by
    apply continuous_iff_isClosed.mpr
    intro s hs
    have hclosed := (((hK.inter_right hs).image hi).isClosed).preimage hf
    have heq : (i ∘ f) ⁻¹' (i '' (K ∩ s)) = f ⁻¹' s := by
      ext x
      constructor
      · rintro ⟨y, hy, he⟩
        have h : y = f x := hinj he
        simpa [h] using hy.2
      · intro hx
        exact ⟨f x, ⟨hr ⟨x, rfl⟩, hx⟩, rfl⟩
    rwa [heq] at hclosed
  constructor
  · rintro ⟨K, hK, hr⟩
    exact upgrade K hK hr
  · intro hE
    constructor
    · intro hc
      simpa only [image_univ] using hE.image hc
    · intro hr
      exact upgrade (range f) hr Subset.rfl
