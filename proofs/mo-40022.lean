import OMAStatements.S_mo_40022
import Mathlib

open OMA.S_mo_40022

private theorem class_bound {n : ℕ} (P : Tables n → Prop) :
    Nat.card (Classes P) ≤ Nat.card (Subtype P) := by
  exact Nat.card_le_card_of_surjective (Quot.mk _) (fun q => Quot.inductionOn q (fun x => ⟨x, rfl⟩))

theorem OMA.solution : type_of% @OMA.S_mo_40022.main := by
  classical
  intro n hn
  have hop : Fintype.card (Op n) = n ^ (n^2) := by
    simp [Op, ← pow_mul, pow_two]
  constructor
  · refine (class_bound _).trans ?_
    rw [Nat.card_eq_fintype_card]
    refine (Fintype.card_subtype_le _).trans ?_
    rw [Fintype.card_prod, hop, two_mul, pow_add]
  · let P := fun t : Tables n => Dioid t ∧ MaxAddition t
    let rank (s : Subtype P) : Equiv.Perm (Fin n) := s.property.2.choose
    have hr (s : Subtype P) (x y : Fin n) : rank s (s.val.1 x y) = max (rank s x) (rank s y) :=
      s.property.2.choose_spec x y
    let f (s : Subtype P) : Equiv.Perm (Fin n) × Op n := (rank s, s.val.2)
    have hf : Function.Injective f := by
      intro s t h
      have he : rank s = rank t := congrArg Prod.fst h
      have hsnd : s.val.2 = t.val.2 := by
        simpa [f] using congrArg Prod.snd h
      apply Subtype.ext
      apply Prod.ext
      · funext x y
        apply (rank t).injective
        simpa only [he] using (hr s x y).trans (by rw [he, hr t])
      · exact hsnd
    refine (class_bound P).trans ?_
    rw [Nat.card_eq_fintype_card]
    refine (Fintype.card_le_of_injective f hf).trans ?_
    simp [Fintype.card_prod, hop, Fintype.card_perm]
