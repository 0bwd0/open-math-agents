import OMAStatements.S_mo_346972
import Mathlib

namespace OMA.S_mo_346972
open Finset
open scoped Classical
variable {K : Type*} [Field K] [Fintype K] {d : ℕ}
private lemma incl (P : Finset (V K d)) (A : Mat K d) : cols A ⊆ P ↔ ∀ j, (fun i => A i j) ∈ P := by classical simp [cols, image_subset_iff]
lemma calcScore (r : ℕ) (a : K) : score d r a ≠ 0 ↔ ∃ D : Finset (V K d), D.card = r ∧ ¬ ∃ A : Mat K d, (∀ j, (fun i => A i j) ∈ Dᶜ) ∧ A.det = a := by
  classical
  let F := fiber d a
  let U : Finset (V K d) := univ
  let L := U.powersetCard r
  let bad (D : Finset (V K d)) := F.filter (fun A => cols A ⊆ Dᶜ)
  have eqv (T : Finset (Mat K d)) (D : Finset (V K d)) : D ⊆ (T.biUnion cols)ᶜ ↔ ∀ A ∈ T, cols A ⊆ Dᶜ := by
    simp only [subset_iff, mem_compl, mem_biUnion]; grind
  have hc (T : Finset (Mat K d)) : ((Fintype.card K ^ d - (T.biUnion cols).card).choose r : ℤ) = ∑ D ∈ L, if D ⊆ (T.biUnion cols)ᶜ then 1 else 0 := by
    have he : L.filter (fun D => D ⊆ (T.biUnion cols)ᶜ) = ((T.biUnion cols)ᶜ).powersetCard r := by ext D; simp [L,U, mem_powersetCard]; tauto
    rw [← sum_filter, he]; simp [card_compl, V]
  have hinner (D : Finset (V K d)) : (∑ T ∈ F.powerset, if D ⊆ (T.biUnion cols)ᶜ then (-1 : ℤ)^T.card else 0) = if bad D = ∅ then 1 else 0 := by
    have he : F.powerset.filter (fun T => D ⊆ (T.biUnion cols)ᶜ) = (bad D).powerset := by
      ext T; simp only [mem_filter, mem_powerset, eqv, bad, subset_iff]; grind
    rw [← sum_filter, he, sum_powerset_neg_one_pow_card]
  have hs : score d r a = ((L.filter (fun D => bad D = ∅)).card : ℤ) := by
    unfold score
    change (∑ T ∈ F.powerset, _ ) = _
    simp_rw [hc, mul_sum, mul_ite, mul_one, mul_zero]
    rw [sum_comm]; simp_rw [hinner]; rw [← sum_filter]; simp
  have hb (D : Finset (V K d)) : bad D = ∅ ↔ ¬ ∃ A : Mat K d, (∀ j, (fun i => A i j) ∈ Dᶜ) ∧ A.det = a := by
    simp [bad, F, fiber, filter_eq_empty_iff, incl]; grind
  rw [hs]; simp only [ne_eq, Int.natCast_eq_zero, card_eq_zero, ← nonempty_iff_ne_empty, Finset.Nonempty, mem_filter, L, U, mem_powersetCard, subset_univ, true_and, hb]

end OMA.S_mo_346972
open OMA.S_mo_346972 Finset
 theorem OMA.solution : type_of% @OMA.S_mo_346972.main := by
  classical
  intro K _ _ d hd
  let S : Set ℕ := {n | ∃ P : Finset (V K d), misses P ∧ P.card = n}
  have hz : 0 ∈ S := by
    refine ⟨∅, ⟨0, ?_⟩, rfl⟩
    rintro ⟨A,h,_⟩; simpa using h ⟨0,hd⟩
  constructor
  · apply Finset.sup_mem S hz
    · intro x hx y hy; rcases le_total x y with h|h
      · simpa [sup_eq_right.mpr h] using hy
      · simpa [sup_eq_left.mpr h] using hx
    · intro r hr
      split_ifs with h
      · obtain ⟨a,ha⟩ := h
        obtain ⟨D,hD,hm⟩ := (calcScore r a).mp ha
        exact ⟨Dᶜ, ⟨a,hm⟩, by simp [card_compl, V,hD]⟩
      · exact hz
  · rintro n ⟨P,⟨a,ha⟩,rfl⟩
    let r := Pᶜ.card
    have hr : r ∈ range (Fintype.card K ^ d + 1) := by simp [r,card_compl,V]
    have h : ∃ b : K, score d r b ≠ 0 := ⟨a, (calcScore r a).mpr ⟨Pᶜ,rfl,by simpa using ha⟩⟩
    unfold answer
    apply le_trans _ (le_sup (f := fun r => if ∃ b : K, score d r b ≠ 0 then Fintype.card K ^ d - r else 0) hr)
    rw [if_pos h]; have hp := P.card_le_univ; simp [V] at hp; simp [r,card_compl,V]; omega
