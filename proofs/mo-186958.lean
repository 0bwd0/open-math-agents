import OMAStatements.S_mo_186958
import Mathlib
open OMA.S_mo_186958
private def Good {A : Type} {k : ℕ} (R : A → A → Prop) (s : Finset A) (f : Fin k → A) := Function.Injective f ∧ (∀ i, f i ∉ s) ∧ ∀ i b, R b (f i) → b ∈ s ∨ ∃ j, j < i ∧ f j = b
private theorem step {A : Type} [DecidableEq A] {k : ℕ} {R : A → A → Prop} {s : Finset A} {f : Fin (k+1) → A} : Good R s f ↔ (f 0 ∉ s ∧ ∀ b, R b (f 0) → b ∈ s) ∧ Good R (insert (f 0) s) (fun i => f i.succ) := by
  constructor
  · rintro ⟨hi, hs, hp⟩
    refine ⟨⟨hs 0, fun b h => ?_⟩, hi.comp (Fin.succ_injective k), fun i => ?_, fun i b h => ?_⟩
    · simpa using hp 0 b h
    · simp [hs, hi.eq_iff]
    · rcases hp i.succ b h with hb | ⟨j,hj,rfl⟩
      · exact Or.inl (Finset.mem_insert_of_mem hb)
      · cases j using Fin.cases with
        | zero => exact Or.inl (Finset.mem_insert_self ..)
        | succ j => exact Or.inr ⟨j, Fin.succ_lt_succ_iff.mp hj, rfl⟩
  · rintro ⟨⟨h0,hp0⟩,hi,hs,hp⟩
    have hn (i : Fin k) : f i.succ ≠ f 0 ∧ f i.succ ∉ s := by simpa using hs i
    refine ⟨?_, ?_, ?_⟩
    · intro i j h
      cases i using Fin.cases <;> cases j using Fin.cases
      · rfl
      · exact False.elim ((hn _).1 h.symm)
      · exact False.elim ((hn _).1 h)
      · exact congrArg Fin.succ (hi h)
    · exact Fin.cases h0 (fun i => (hn i).2)
    · intro i; cases i using Fin.cases with
      | zero => exact fun b h => Or.inl (hp0 b h)
      | succ i =>
        intro b h
        rcases hp i b h with hb | ⟨j,hj,he⟩
        · rcases Finset.mem_insert.mp hb with rfl | hb
          · exact Or.inr ⟨0, Nat.zero_lt_succ _, rfl⟩
          · exact Or.inl hb
        · exact Or.inr ⟨j.succ, Fin.succ_lt_succ_iff.mpr hj, he⟩
open Classical in
private theorem count {A : Type} [Fintype A] (R : A → A → Prop) (k : ℕ) (s : Finset A) : Fintype.card {f : Fin k → A // Good R s f} = ways R s k := by
  classical
  induction k generalizing s with
  | zero =>
    have h : ∀ f : Fin 0 → A, Good R s f := fun f => ⟨Function.injective_of_subsingleton f, by simp, by simp⟩
    simp [Fintype.card_subtype,h,ways]
  | succ k ih =>
    let P := fun a : A => a ∉ s ∧ ∀ b, R b a → b ∈ s
    let E : {f : Fin (k+1) → A // Good R s f} ≃ ((a : {a // P a}) × {g : Fin k → A // Good R (insert a.val s) g}) := {
      toFun := fun f => ⟨⟨f.val 0,(step.mp f.property).1⟩, ⟨_,(step.mp f.property).2⟩⟩
      invFun := fun ⟨a,g⟩ => ⟨Fin.cons a.val g.val, step.mpr (by simpa using And.intro a.property g.property)⟩
      left_inv := by intro f; apply Subtype.ext; funext i; cases i using Fin.cases <;> simp
      right_inv := by rintro ⟨⟨a,h⟩,⟨g,hg⟩⟩; rfl }
    rw [Fintype.card_congr E, Fintype.card_sigma]
    simp only [ih,ways]
    rw [← Finset.sum_filter, Finset.sum_subtype _ (p := P) (by simp [P])]
open Classical in
theorem OMA.solution : type_of% @OMA.S_mo_186958.main := by
  classical
  intro n l _ _ r
  rw [← count]
  apply Fintype.card_congr
  apply Equiv.subtypeEquivRight
  intro f
  constructor
  · rintro ⟨hf,h⟩
    refine ⟨hf.1, by simp, fun i b hb => ?_⟩
    obtain ⟨j,rfl⟩ := hf.2 b
    exact Or.inr ⟨j,h j i hb,rfl⟩
  · rintro ⟨hi,_,hp⟩
    refine ⟨(Fintype.bijective_iff_injective_and_card f).2 ⟨hi,by simp⟩, fun i j h => ?_⟩
    rcases hp j _ h with he | ⟨t,ht,he⟩
    · simp at he
    · simpa [hi he] using ht
