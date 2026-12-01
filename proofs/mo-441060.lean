import OMAStatements.S_mo_441060
import Mathlib

open Set OMA.S_mo_441060

theorem OMA.solution : type_of% @OMA.S_mo_441060.main := by
  intro X _ r
  have hs (V : Set X) : hit r V = Quotient.mk r ⁻¹' (Quotient.mk r '' V) := by
    ext x
    constructor
    · rintro ⟨y, hxy, hy⟩
      exact ⟨y, hy, (Quotient.sound hxy).symm⟩
    · rintro ⟨y, hy, he⟩
      exact ⟨y, Quotient.exact he.symm, hy⟩
  have ho (W : Set (Quotient r)) : IsOpen W ↔ IsOpen (Quotient.mk r ⁻¹' W) := Iff.rfl
  have hc (W : Set (Quotient r)) : IsClosed W ↔ IsClosed (Quotient.mk r ⁻¹' W) := by
    simpa only [Set.preimage_compl, isOpen_compl_iff] using ho Wᶜ
  constructor
  · constructor
    · intro h V hv
      exact (ho _).mpr (hs V ▸ h V hv)
    · intro h V hv
      rw [hs]
      exact (ho _).mp (h V hv)
  · constructor
    · intro h V hv
      exact (hc _).mpr (hs V ▸ h V hv)
    · intro h V hv
      rw [hs]
      exact (hc _).mp (h V hv)
