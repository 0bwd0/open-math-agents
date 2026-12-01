import OMAStatements.S_mo_263770
import Mathlib
namespace OMA.S_mo_263770
private noncomputable def ball {G : Type*} [Group G] (B : Finset G) : ℕ → Finset G := by
  classical
  exact Nat.rec {1} (fun _ S => insert 1 (((B ∪ B.image (fun a => a⁻¹)).product S).image (fun p => p.1 * p.2)))
private theorem contains {G : Type*} [Group G] (B : Finset G) (n : ℕ) (w : List G)
    (hw : ∀ a ∈ w, a ∈ B ∨ a⁻¹ ∈ B) (hn : w.length ≤ n) : w.prod ∈ ball B n := by
  classical
  induction n generalizing w with
  | zero =>
    have : w = [] := List.length_eq_zero_iff.mp (by omega)
    simp [this, ball]
  | succ n ih =>
    cases w with
    | nil => simp [ball]
    | cons a w =>
      simp only [List.length_cons] at hn
      apply Finset.mem_insert_of_mem
      apply Finset.mem_image.mpr
      refine ⟨(a, w.prod), Finset.mem_product.mpr ⟨?_, ih w (fun x hx => hw x (by simp [hx])) (by omega)⟩, rfl⟩
      rcases hw a (by simp) with h | h
      · exact Finset.mem_union_left _ h
      · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨a⁻¹, h, inv_inv a⟩)
end OMA.S_mo_263770
open OMA.S_mo_263770
theorem OMA.solution : type_of% @OMA.S_mo_263770.main := by
  classical
  intro G _ B hB
  refine ⟨fun n => (ball B n).powerset.sup (fun C => B.sup (lengthOf C)), ?_⟩
  intro C _ b hb
  apply (Finset.le_sup (f := lengthOf C) hb).trans
  apply Finset.le_sup (f := fun D => B.sup (lengthOf D))
  apply Finset.mem_powerset.mpr
  intro x hx
  have h := Nat.find_spec (hB x)
  obtain ⟨w, he, hw, rfl⟩ := h
  apply contains B _ w hw
  rw [he]
  have e : Nat.find (hB w.prod) = lengthOf B w.prod := by simp [lengthOf, hB w.prod]
  rw [e]
  exact Finset.single_le_sum (f := lengthOf B) (fun _ _ => Nat.zero_le _) hx
