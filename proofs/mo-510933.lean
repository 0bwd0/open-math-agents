import OMAStatements.S_mo_510933
import Mathlib

open Finset

private def shift (s : Finset ℕ) (m : ℕ) := s.image (· + m)

private lemma expandShift (s : Finset ℕ) (m j : ℕ) :
    ∑ x ∈ shift s m, x^j = (∑ i ∈ range j, (∑ x ∈ s, x^i) * m^(j-i) * j.choose i) + ∑ x ∈ s, x^j := by
  rw [shift, sum_image (fun x _ y _ h => Nat.add_right_cancel h)]
  simp_rw [add_pow]
  rw [sum_comm, sum_range_succ]
  simp [sum_mul]

private lemma construct (k : ℕ) : ∃ (A B : Finset ℕ) (m : ℕ),
    A.card = 2^k ∧ B.card = 2^k ∧ 0 ∈ B ∧ Disjoint A B ∧
    (∀ x ∈ A, x < m) ∧ (∀ x ∈ B, x < m) ∧
    ∀ j ≤ k, ∑ x ∈ A, x^j = ∑ x ∈ B, x^j := by
  induction k with
  | zero =>
    refine ⟨{1}, {0}, 2, by simp, by simp, by simp, by simp, by simp, by simp, ?_⟩
    intro j hj
    have : j = 0 := by omega
    simp [this]
  | succ k ih =>
    obtain ⟨A,B,m,ca,cb,h0,hd,ha,hb,he⟩ := ih
    have sep (s t : Finset ℕ) (hs : ∀ x ∈ s, x < m) : Disjoint s (shift t m) := by
      rw [Finset.disjoint_left]
      intro x hx ht
      obtain ⟨y,hy,rfl⟩ := mem_image.mp ht
      specialize hs _ hx
      omega
    have cardS (s : Finset ℕ) : (shift s m).card = s.card := card_image_of_injective _ (fun _ _ h => Nat.add_right_cancel h)
    have bounded (s t : Finset ℕ) (hs : ∀ x ∈ s, x < m) (ht : ∀ x ∈ t, x < m) : ∀ x ∈ s ∪ shift t m, x < m+m := by
      intro x hx
      rcases mem_union.mp hx with h | h
      · specialize hs _ h
        omega
      · obtain ⟨y,hy,rfl⟩ := mem_image.mp h
        specialize ht _ hy
        omega
    refine ⟨A ∪ shift B m, B ∪ shift A m, m+m, ?_, ?_, mem_union_left _ h0, ?_, bounded _ _ ha hb, bounded _ _ hb ha, ?_⟩
    · rw [card_union_of_disjoint (sep _ _ ha), cardS, ca, cb, pow_succ]; omega
    · rw [card_union_of_disjoint (sep _ _ hb), cardS, ca, cb, pow_succ]; omega
    · rw [Finset.disjoint_union_left, Finset.disjoint_union_right, Finset.disjoint_union_right]
      refine ⟨⟨hd, sep _ _ ha⟩, (sep _ _ hb).symm, ?_⟩
      rw [Finset.disjoint_left]
      intro x hx hy
      obtain ⟨b,hb',rfl⟩ := mem_image.mp hx
      obtain ⟨a,ha',hab⟩ := mem_image.mp hy
      have : a = b := Nat.add_right_cancel hab
      exact Finset.disjoint_left.mp hd ha' (this ▸ hb')
    · intro j hj
      rw [sum_union (sep _ _ ha), sum_union (sep _ _ hb), expandShift, expandShift]
      have h : (∑ i ∈ range j, (∑ x ∈ A, x^i) * m^(j-i) * j.choose i) = (∑ i ∈ range j, (∑ x ∈ B, x^i) * m^(j-i) * j.choose i) := by
        apply sum_congr rfl
        intro i hi
        have hi' := mem_range.mp hi
        rw [he i (by omega)]
      rw [h]; omega

theorem OMA.solution : type_of% @OMA.S_mo_510933.main := by
  intro k hk
  obtain ⟨A,B,m,ca,cb,h0,hd,_,_,he⟩ := construct k
  refine ⟨A,B.erase 0,ca,?_,fun ha => Finset.disjoint_left.mp hd ha h0,notMem_erase _ _,hd.mono_right (erase_subset _ _),?_⟩
  · rw [card_erase_of_mem h0, cb]
  · rw [he k le_rfl]
    have h := sum_erase_add B (fun x => x^k) h0
    simpa [zero_pow (by omega : k ≠ 0)] using h.symm
