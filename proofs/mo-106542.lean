import OMAStatements.S_mo_106542
import Mathlib
namespace Popular
open OMA.S_mo_106542
abbrev K (q : ℕ) := Fin (2^q)
abbrev I (q : ℕ) := Fin q × K q
abbrev V (q : ℕ) := (Fin q × Fin q) ⊕ I q
def pt {q : ℕ} (b : Bool) (i j : Fin q) : V q := Sum.inl (if b then (j,i) else (i,j))
noncomputable def line {q : ℕ} (b : Bool) (x : I q) : Finset (V q) := by
  classical exact insert (Sum.inr x) (Finset.univ.image (pt b x.1))
private theorem memline {q} (b) (x : I q) (v) : v ∈ line b x ↔ v = Sum.inr x ∨ ∃ j, pt b x.1 j = v := by classical simp [line]
private theorem good {q} (b) (z : K q) : Good (@line q b) (q+1) := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · rintro (⟨i,j⟩|x)
    · cases b
      · exact ⟨(i,z), (memline ..).2 (.inr ⟨j,rfl⟩)⟩
      · exact ⟨(j,z), (memline ..).2 (.inr ⟨i,rfl⟩)⟩
    · exact ⟨x,(memline ..).2 (.inl rfl)⟩
  · intro x
    unfold line
    calc
      _ ≤ _ := Finset.card_insert_le ..
      _ ≤ q+1 := by gcongr; exact le_trans Finset.card_image_le (by simp)
  · intro x y h
    rcases (memline ..).1 (h ((memline b x _).2 (.inl rfl))) with h'|⟨j,h'⟩
    · exact Sum.inr.inj h'
    · cases h'
private theorem bound {q} (b) (v : V q) : degree (@line q b) v ≤ 2^q := by
  classical
  unfold degree
  calc
    _ ≤ (Finset.univ : Finset (K q)).card := by
      apply Finset.card_le_card_of_injOn (fun x : I q => x.2)
      · simp [Set.MapsTo]
      · intro x hx y hy he
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, memline] at hx hy
        apply Prod.ext _ he
        cases v with
        | inr a => simp [pt] at hx hy; grind
        | inl a => cases b <;> simp [pt] at hx hy <;> grind
    _ = 2^q := by simp [K]
end Popular
open Popular OMA.S_mo_106542
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_106542.main) := by
  classical
  intro h
  obtain ⟨N,h⟩ := h 2 2 3
  let q := N+2
  have hq : 2 ≤ q := by dsimp [q]; omega
  have hp : 0 < 2^q := by positivity
  have hv : Fintype.card (V q) = q*q + q*2^q := by simp [V,I,K]
  have hi : Fintype.card (I q) = q*2^q := by simp [I,K]
  have ha : 2^q ≤ Fintype.card (V q) := by rw [hv]; nlinarith
  have hb : q ≤ Fintype.card (V q) := by rw [hv]; nlinarith
  have hl := (Nat.le_log2 (by omega : Fintype.card (V q) ≠ 0)).2 ha
  let z : K q := ⟨0,hp⟩
  obtain ⟨v,hv'⟩ := h (V q) (I q) (I q) (line false) (line true) (q+1) (by omega) (by dsimp [q] at *; omega) (by dsimp [q]; omega) (by omega) (by rw [hi,hv]; nlinarith [Nat.one_le_pow q 2 (by decide : 0 < 2)]) (good false z) (good true z) (fun i j => ⟨Sum.inl (i.1,j.1),(memline ..).2 (.inr ⟨_,rfl⟩),(memline ..).2 (.inr ⟨_,rfl⟩)⟩)
  rw [hi] at hv'
  have hf := Nat.mul_le_mul_left (q+1) (bound false v)
  have ht := Nat.mul_le_mul_left (q+1) (bound true v)
  rcases hv' with h'|h' <;> nlinarith
