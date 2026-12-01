import OMAStatements.S_oeis_a225518
import Mathlib
open OMA.S_oeis_a225518

theorem OMA.solution : type_of% @OMA.S_oeis_a225518.main := by
  intro n
  let s := (Finset.range ((2*n+1)/8+1)).filter (fun q => q.Prime ∧ (2*n+1-8*q).Prime)
  change Nat.card (reps n) = s.card
  let e : reps n ≃ ↥s := {
    toFun := fun x => ⟨x.val.2, by
      obtain ⟨⟨p,q⟩,hp,hq,h⟩ := x
      apply Finset.mem_filter.mpr
      dsimp at h hp hq ⊢
      exact ⟨Finset.mem_range.mpr (by omega),hq, by rwa [show 2*n+1-8*q = p by omega]⟩⟩
    invFun := fun ⟨q,h⟩ => ⟨(2*n+1-8*q,q), by
      obtain ⟨hr,hq,hp⟩ := Finset.mem_filter.mp h
      have hb := Finset.mem_range.mp hr
      exact ⟨hp,hq,by dsimp; omega⟩⟩
    left_inv := by
      rintro ⟨⟨p,q⟩,hp,hq,h⟩
      apply Subtype.ext
      dsimp at h ⊢
      congr 1 <;> omega
    right_inv := by intro q; rfl }
  simpa using Nat.card_congr e
