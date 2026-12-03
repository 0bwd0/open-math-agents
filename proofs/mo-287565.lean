import OMAStatements.S_mo_287565
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max

open Finset

theorem OMA.solution : type_of% @OMA.S_mo_287565.main := by
  intro n hn G _ _ M x hDE
  classical
  let all : Finset (Fin n × Fin n) := (Finset.univ : Finset (Fin n)) ×ˢ (Finset.univ : Finset (Fin n))
  let off : Finset (Fin n × Fin n) := all.filter (fun p => p.1 ≠ p.2)
  let diag : Finset (Fin n × Fin n) := all.filter (fun p => p.1 = p.2)
  let T : Finset G := Finset.univ.erase 0
  let P : G → Finset (Fin n × Fin n) := fun t => all.filter (fun p => x p.2 = x p.1 + t)
  have hoff_card : off.card = n * (n - 1) := by
    have hdisj : Disjoint off diag :=
      Finset.disjoint_filter.mpr (fun _ _ h1 h2 => h1 h2)
    have hunion : off ∪ diag = all := by
      ext p
      simp only [off, diag, mem_union, mem_filter]
      constructor
      · rintro (⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp
      · intro hp
        by_cases h : p.1 = p.2
        · exact Or.inr ⟨hp, h⟩
        · exact Or.inl ⟨hp, h⟩
    have hdiag : diag.card = n := by
      have hdiag_eq : diag = (Finset.univ : Finset (Fin n)).image (fun i : Fin n => (i, i)) := by
        ext ⟨i, j⟩
        simp only [diag, all, mem_filter, mem_product, mem_univ, and_self, true_and, mem_image,
          Prod.mk.injEq]
        constructor
        · rintro rfl; exact ⟨i, rfl, rfl⟩
        · rintro ⟨a, rfl, rfl⟩; rfl
      rw [hdiag_eq, Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj h).1),
          Finset.card_univ, Fintype.card_fin]
    have htot := Finset.card_union_of_disjoint hdisj
    rw [hunion, Finset.card_product, Finset.card_univ, Fintype.card_fin, hdiag] at htot
    have hmul : n * n = n * (n - 1) + n := by
      cases n with
      | zero => omega
      | succ m =>
        simp only [Nat.add_sub_cancel, Nat.mul_succ]
    omega
  have hmap : ∀ p ∈ off, x p.2 - x p.1 ∈ T := by
    intro p hp
    simp only [off, all, mem_filter, mem_product, mem_univ, and_self, true_and] at hp
    simp only [T, mem_erase, mem_univ, and_true, ne_eq, sub_eq_zero]
    intro h
    exact hp (x.injective h).symm
  have hfiber : ∀ t ∈ T, off.filter (fun p => x p.2 - x p.1 = t) = P t := by
    intro t ht
    have ht0 : t ≠ 0 := (Finset.mem_erase.mp ht).1
    ext p
    simp only [off, P, all, mem_filter, mem_product, mem_univ, and_self, true_and]
    constructor
    · rintro ⟨_, h⟩
      rw [← h, add_sub_cancel]
    · intro h
      refine ⟨?_, ?_⟩
      · intro heq
        rw [heq] at h
        have hzero : t = 0 := by
          have := congrArg (fun g => -x p.2 + g) h
          simpa using this.symm
        exact ht0 hzero
      · rw [h, add_sub_cancel_left]
  have hsum : T.sum (fun t => (P t).card) = off.card := by
    rw [Finset.card_eq_sum_card_fiberwise hmap]
    refine Finset.sum_congr rfl fun t ht => ?_
    rw [hfiber t ht]
  have hT_nonempty : T.Nonempty := by
    have h01 : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by simp
    have hmem : ((⟨0, by omega⟩ : Fin n), (⟨1, by omega⟩ : Fin n)) ∈ off := by
      simp [off, all, h01]
    exact ⟨_, hmap _ hmem⟩
  have hT_card : T.card = Fintype.card G - 1 := by
    simp [T]
  obtain ⟨t, htT, htmax⟩ := Finset.exists_max_image T (fun t => (P t).card) hT_nonempty
  have hbound : n * (n - 1) ≤ (Fintype.card G - 1) * (P t).card := by
    rw [← hoff_card, ← hsum, ← hT_card]
    calc T.sum (fun s => (P s).card) ≤ T.sum (fun _ => (P t).card) := Finset.sum_le_sum htmax
      _ = T.card * (P t).card := by simp
  refine ⟨t, P t, (Finset.mem_erase.mp htT).1, ?_, ?_, hbound⟩
  · intro p hp
    exact (Finset.mem_filter.mp hp).2
  · refine ⟨?_, ?_, ?_, ?_⟩
    · intro p hp q hq heq
      have hp' : x p.2 = x p.1 + t := (Finset.mem_filter.mp hp).2
      have hq' : x q.2 = x q.1 + t := (Finset.mem_filter.mp hq).2
      have h2 : p.2 = q.2 := x.injective (by rw [hp', hq', heq])
      exact Prod.ext heq h2
    · intro p hp q hq heq
      have hp' : x p.2 = x p.1 + t := (Finset.mem_filter.mp hp).2
      have hq' : x q.2 = x q.1 + t := (Finset.mem_filter.mp hq).2
      have h1 : p.1 = q.1 := x.injective (by
        have : x p.1 + t = x q.1 + t := by rw [← hp', ← hq', heq]
        exact add_right_cancel this)
      exact Prod.ext h1 heq
    · intro p hp heq
      have hp' : x p.2 = x p.1 + t := (Finset.mem_filter.mp hp).2
      rw [heq] at hp'
      have ht0 : t = 0 := by
        have := congrArg (fun g => -x p.2 + g) hp'
        simpa using this.symm
      exact (Finset.mem_erase.mp htT).1 ht0
    · intro p hp q hq
      have hp' : x p.2 = x p.1 + t := (Finset.mem_filter.mp hp).2
      have hq' : x q.2 = x q.1 + t := (Finset.mem_filter.mp hq).2
      apply hDE
      rw [hp', hq', add_sub_add_right_eq_sub]
