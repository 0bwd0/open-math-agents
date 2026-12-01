import OMAStatements.S_mo_118239
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_118239.main := by
  intro p t hp ht htp
  letI : Fact p.Prime := ⟨hp⟩
  let A : Finset (ZMod p) := (Finset.Icc 1 t).image (fun a : ℕ => (a : ZMod p))
  change max 1 (2 * t - (p - 1)) ≤ (A ∩ A.image Inv.inv).card
  have hA : A.card = t := by
    unfold A
    rw [Finset.card_image_of_injOn, Nat.card_Icc]
    · omega
    · intro a ha b hb hab
      have hv := congrArg ZMod.val hab
      simpa only [ZMod.val_natCast_of_lt (lt_of_le_of_lt (Finset.mem_Icc.mp ha).2 htp),
        ZMod.val_natCast_of_lt (lt_of_le_of_lt (Finset.mem_Icc.mp hb).2 htp)] using hv
  have hB : (A.image Inv.inv).card = t := by
    rw [Finset.card_image_of_injective _ inv_injective, hA]
  have hzero : (0 : ZMod p) ∉ A := by
    intro hz
    obtain ⟨a, ha, he⟩ := Finset.mem_image.mp hz
    have hv := congrArg ZMod.val he
    rw [ZMod.val_natCast_of_lt (lt_of_le_of_lt (Finset.mem_Icc.mp ha).2 htp), ZMod.val_zero] at hv
    have := (Finset.mem_Icc.mp ha).1
    omega
  have hun : A ∪ A.image Inv.inv ⊆ Finset.univ.erase 0 := by
    intro x hx
    apply Finset.mem_erase.mpr
    refine ⟨?_, Finset.mem_univ _⟩
    rintro rfl
    rcases Finset.mem_union.mp hx with h | h
    · exact hzero h
    · obtain ⟨a, ha, he⟩ := Finset.mem_image.mp h
      exact hzero ((inv_eq_zero.mp he) ▸ ha)
  have hU := Finset.card_le_card hun
  rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card] at hU
  have hcard := Finset.card_union_add_card_inter A (A.image Inv.inv)
  have hone : (1 : ZMod p) ∈ A := Finset.mem_image.mpr ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, ht⟩, Nat.cast_one⟩
  have hpos : 0 < (A ∩ A.image Inv.inv).card := Finset.card_pos.mpr ⟨1, Finset.mem_inter.mpr ⟨hone, Finset.mem_image.mpr ⟨1, hone, inv_one⟩⟩⟩
  omega
