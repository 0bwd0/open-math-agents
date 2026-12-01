import OMAStatements.S_mo_488962
import Mathlib

open OMA.S_mo_488962

private abbrev Boundary := {p : Voxel // ∃ i, p i = 0 ∨ p i = 3}

private theorem boundary_count : Fintype.card Boundary = 56 := by decide

private def incl : Boundary ↪ Voxel := ⟨Subtype.val, Subtype.val_injective⟩

private theorem fixedSurface (s : Finset Boundary) : surface (s.map incl) = s.map incl := by
  classical
  ext p
  constructor
  · exact fun h => (Finset.mem_filter.mp h).1
  · intro h
    apply Finset.mem_filter.mpr
    refine ⟨h, ?_⟩
    obtain ⟨b, _, rfl⟩ := Finset.mem_map.mp h
    obtain ⟨i, hi | hi⟩ := b.property
    · exact ⟨i, Or.inl (fun q _ _ => by change b.val i ≤ q i; rw [hi]; exact Fin.zero_le _)⟩
    · exact ⟨i, Or.inr (fun q _ _ => by change q i ≤ b.val i; rw [hi]; exact Fin.le_last _)⟩

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_488962.main) := by
  classical
  intro h
  let f : Finset Boundary → Set.range surface := fun s => ⟨s.map incl, s.map incl, fixedSurface s⟩
  have inj : Function.Injective f := by
    intro a b hab
    apply Finset.map_injective incl
    exact congrArg Subtype.val hab
  have bound := Nat.card_le_card_of_injective f inj
  rw [h, Nat.card_eq_fintype_card, Fintype.card_finset, boundary_count] at bound
  norm_num at bound
