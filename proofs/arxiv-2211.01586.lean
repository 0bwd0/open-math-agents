import OMAStatements.S_arxiv_2211_01586
import Mathlib

namespace W291B
open OMA.S_arxiv_2211_01586

def cc {n : ℕ} (la : Nat.Partition n) (x : ℕ) : ℕ :=
  Multiset.card (la.parts.filter (fun k => x < k))

lemma mem_diagram {n : ℕ} (la : Nat.Partition n) (s : ℕ × ℕ) :
    s ∈ diagram la ↔ s.2 < cc la s.1 := Iff.rfl

lemma cc_anti {n : ℕ} (la : Nat.Partition n) {a b : ℕ} (h : a ≤ b) : cc la b ≤ cc la a := by
  unfold cc
  apply Multiset.card_le_card
  apply Multiset.monotone_filter_right
  intro k hk; omega

lemma cc_succ_aux (m : Multiset ℕ) (x : ℕ) :
    Multiset.card (m.filter (fun k => x < k)) =
      Multiset.card (m.filter (fun k => x + 1 < k)) + m.count (x + 1) := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a m ih =>
    simp only [Multiset.filter_cons, Multiset.count_cons]
    by_cases h1 : x < a <;> by_cases h2 : x + 1 < a <;> by_cases h3 : x + 1 = a <;>
      simp [h1, h2, h3, ih] <;> omega

lemma cc_succ {n : ℕ} (la : Nat.Partition n) (x : ℕ) :
    cc la x = cc la (x + 1) + la.parts.count (x + 1) := cc_succ_aux _ _

lemma removable_eq {n : ℕ} (la : Nat.Partition n) :
    removable la = ↑(la.parts.toFinset.image (fun k => (k - 1, cc la (k - 1) - 1))) := by
  ext ⟨x, y⟩
  simp only [removable, Set.mem_ofPred_eq, Finset.coe_image, Set.mem_image, Finset.mem_coe,
    Multiset.mem_toFinset, Prod.mk.injEq]
  constructor
  · rintro ⟨hs, hl⟩
    rw [mem_diagram] at hs
    have h1 : ¬ (x + 1, y) ∈ diagram la := by
      intro h
      have := hl (show (x, y) ≤ (x + 1, y) from ⟨by simp, le_rfl⟩) ⟨h, by simp⟩
      exact this.2 rfl
    have h2 : ¬ (x, y + 1) ∈ diagram la := by
      intro h
      have := hl (show (x, y) ≤ (x, y + 1) from ⟨le_rfl, by simp⟩) ⟨h, by simp⟩
      exact this.2 rfl
    rw [mem_diagram] at h1 h2
    simp only at hs h1 h2
    have := cc_succ la x
    have hc : 0 < la.parts.count (x + 1) := by omega
    refine ⟨x + 1, Multiset.count_pos.mp hc, by simp, by simp; omega⟩
  · rintro ⟨k, hk, rfl, rfl⟩
    have kpos := la.parts_pos hk
    have hcnt : 0 < la.parts.count k := Multiset.count_pos.mpr hk
    have hcs := cc_succ la (k - 1)
    rw [Nat.sub_add_cancel kpos] at hcs
    refine ⟨by rw [mem_diagram]; simp only; omega, ?_⟩
    rintro ⟨a1, a2⟩ ⟨b1, b2⟩ hba ⟨ha, hne⟩
    rw [Set.mem_singleton_iff] at hne
    obtain ⟨hb1, hb2⟩ := hba
    simp only at hb1 hb2
    rw [mem_diagram] at ha
    simp only at ha
    refine ⟨?_, ?_⟩
    · rw [mem_diagram]; simp only
      have := cc_anti la hb1; omega
    · rw [Set.mem_singleton_iff]
      intro heq
      simp only [Prod.mk.injEq] at heq
      obtain ⟨e1, e2⟩ := heq
      rcases Nat.lt_or_ge (k - 1) a1 with h | h
      · have := cc_anti la (show k ≤ a1 by omega); omega
      · have : a1 = k - 1 := by omega
        subst this
        apply hne
        simp only [Prod.mk.injEq, true_and]
        omega

lemma addable_eq {n : ℕ} (la : Nat.Partition n) :
    addable la = ↑((insert 0 la.parts.toFinset).image (fun k => (k, cc la k))) := by
  ext ⟨x, y⟩
  simp only [addable, Set.mem_ofPred_eq, Finset.coe_image, Set.mem_image, Finset.mem_coe,
    Finset.mem_insert, Multiset.mem_toFinset, Prod.mk.injEq]
  constructor
  · rintro ⟨hs, hl⟩
    rw [mem_diagram] at hs
    simp only at hs
    have hy : y = cc la x := by
      rcases Nat.eq_zero_or_pos y with h | h
      · omega
      · have h3 := hl (show (x, y - 1) ≤ (x, y) from ⟨le_rfl, by simp⟩) (Set.mem_insert _ _)
        rcases h3 with h3 | h3
        · simp only [Prod.mk.injEq, true_and] at h3; omega
        · rw [mem_diagram] at h3; simp only at h3; omega
    refine ⟨x, ?_, rfl, hy.symm⟩
    rcases Nat.eq_zero_or_pos x with h | h
    · left; exact h
    · right
      have h3 := hl (show (x - 1, y) ≤ (x, y) from ⟨by simp, le_rfl⟩) (Set.mem_insert _ _)
      rcases h3 with h3 | h3
      · simp only [Prod.mk.injEq, and_true] at h3; omega
      · rw [mem_diagram] at h3; simp only at h3
        have hcs := cc_succ la (x - 1)
        rw [Nat.sub_add_cancel h] at hcs
        exact Multiset.count_pos.mp (by omega)
  · rintro ⟨k, hk, rfl, rfl⟩
    refine ⟨by rw [mem_diagram]; simp, ?_⟩
    rintro ⟨a1, a2⟩ ⟨b1, b2⟩ hba ha
    obtain ⟨hb1, hb2⟩ := hba
    simp only at hb1 hb2
    rcases ha with ha | ha
    · simp only [Prod.mk.injEq] at ha
      obtain ⟨rfl, rfl⟩ := ha
      rcases Nat.lt_or_ge b2 (cc la a1) with h | h
      · right; rw [mem_diagram]; simp only
        have := cc_anti la hb1; omega
      · rcases Nat.lt_or_ge b1 a1 with h' | h'
        · right; rw [mem_diagram]; simp only
          rcases hk with hk | hk
          · omega
          · have hcnt : 0 < la.parts.count a1 := Multiset.count_pos.mpr hk
            have hcs := cc_succ la (a1 - 1)
            rw [Nat.sub_add_cancel (by omega)] at hcs
            have := cc_anti la (show b1 ≤ a1 - 1 by omega); omega
        · left; simp only [Prod.mk.injEq]; omega
    · right
      rw [mem_diagram] at ha ⊢; simp only at ha ⊢
      have := cc_anti la hb1; omega

lemma card_removable {n : ℕ} (la : Nat.Partition n) :
    (removable la).ncard = la.parts.toFinset.card := by
  rw [removable_eq, Set.ncard_coe_finset]
  apply Finset.card_image_of_injOn
  intro a ha b hb hab
  simp only [Finset.mem_coe, Multiset.mem_toFinset] at ha hb
  have := la.parts_pos ha
  have := la.parts_pos hb
  simp only [Prod.mk.injEq] at hab
  omega

lemma card_addable {n : ℕ} (la : Nat.Partition n) :
    (addable la).ncard = la.parts.toFinset.card + 1 := by
  rw [addable_eq, Set.ncard_coe_finset, Finset.card_image_of_injective]
  · rw [Finset.card_insert_of_notMem]
    intro h
    rw [Multiset.mem_toFinset] at h
    exact lt_irrefl _ (la.parts_pos h)
  · intro a b h
    simp only [Prod.mk.injEq] at h
    exact h.1

lemma toFinset_card {N : ℕ} (la : Nat.Partition N) :
    la.parts.toFinset.card =
      ∑ k ∈ Finset.range N, if k + 1 ∈ la.parts then 1 else 0 := by
  rw [← Finset.card_filter]
  have : la.parts.toFinset =
      ((Finset.range N).filter (fun k => k + 1 ∈ la.parts)).image (fun k => k + 1) := by
    ext a
    simp only [Multiset.mem_toFinset, Finset.mem_image, Finset.mem_filter, Finset.mem_range]
    constructor
    · intro h
      have := la.parts_pos h
      have := Nat.Partition.le_of_mem_parts h
      exact ⟨a - 1, ⟨by omega, by rwa [Nat.sub_add_cancel (by omega)]⟩, by omega⟩
    · rintro ⟨k, ⟨_, hk⟩, rfl⟩; exact hk
  rw [this, Finset.card_image_of_injective _ (add_left_injective 1)]

lemma count_with (N k : ℕ) (hk : k < N) :
    (Finset.univ.filter (fun la : Nat.Partition N => k + 1 ∈ la.parts)).card =
      Fintype.card (Nat.Partition (N - 1 - k)) := by
  rw [← Fintype.card_subtype]
  rw [Fintype.card_congr (Nat.Partition.partitionWithPartEquiv (n := N) (a := k + 1)
    (by omega) (by omega))]
  rw [show N - (k + 1) = N - 1 - k by omega]

lemma key (N : ℕ) :
    ∑ la : Nat.Partition N, la.parts.toFinset.card =
      ∑ l ∈ Finset.range N, Fintype.card (Nat.Partition l) := by
  simp_rw [toFinset_card]
  rw [Finset.sum_comm]
  rw [← Finset.sum_range_reflect (fun l => Fintype.card (Nat.Partition l)) N]
  apply Finset.sum_congr rfl
  intro k hk
  rw [Finset.mem_range] at hk
  rw [← Finset.card_filter, count_with N k hk]

end W291B

open W291B in
theorem OMA.solution : type_of% @OMA.S_arxiv_2211_01586.main := by
  intro n
  simp_rw [card_addable, card_removable]
  rw [key (n + 1), Finset.sum_add_distrib, key n, Finset.sum_range_succ]
  simp
