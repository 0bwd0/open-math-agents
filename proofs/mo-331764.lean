import OMAStatements.S_mo_331764
import Mathlib

namespace OMA.P244

open OMA.S_mo_331764

theorem mm_comm (x y : ℝ) : minmod x y = minmod y x := by
  unfold minmod
  by_cases h1 : 0 ≤ x ∧ 0 ≤ y
  · rw [if_pos h1, if_pos ⟨h1.2, h1.1⟩, min_comm]
  · rw [if_neg h1, if_neg (show ¬(0 ≤ y ∧ 0 ≤ x) from fun h => h1 ⟨h.2, h.1⟩)]
    by_cases h2 : x ≤ 0 ∧ y ≤ 0
    · rw [if_pos h2, if_pos (show y ≤ 0 ∧ x ≤ 0 from ⟨h2.2, h2.1⟩), max_comm]
    · rw [if_neg h2, if_neg (show ¬(y ≤ 0 ∧ x ≤ 0) from fun h => h2 ⟨h.2, h.1⟩)]

theorem mm_b (x y : ℝ) :
    (0 ≤ x → 0 ≤ minmod x y ∧ minmod x y ≤ x) ∧ (x ≤ 0 → x ≤ minmod x y ∧ minmod x y ≤ 0) := by
  unfold minmod
  by_cases h1 : 0 ≤ x ∧ 0 ≤ y
  · rw [if_pos h1]
    obtain ⟨a, b⟩ := h1
    refine ⟨fun _ => ⟨le_min a b, min_le_left _ _⟩, fun h => ⟨?_, ?_⟩⟩
    · have : x = 0 := le_antisymm h a
      subst this
      exact le_min le_rfl b
    · exact (min_le_left _ _).trans h
  · rw [if_neg h1]
    by_cases h2 : x ≤ 0 ∧ y ≤ 0
    · rw [if_pos h2]
      obtain ⟨a, b⟩ := h2
      refine ⟨fun h => ⟨?_, ?_⟩, fun _ => ⟨le_max_left _ _, max_le a b⟩⟩
      · have : x = 0 := le_antisymm a h
        subst this
        exact le_max_left _ _
      · exact max_le le_rfl (b.trans h)
    · rw [if_neg h2]
      exact ⟨fun h => ⟨le_rfl, h⟩, fun h => ⟨h, le_rfl⟩⟩

theorem sq_bd (c d s s' : ℝ) (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (hs : (0 ≤ d → 0 ≤ s ∧ s ≤ d) ∧ (d ≤ 0 → d ≤ s ∧ s ≤ 0))
    (hs' : (0 ≤ d → 0 ≤ s' ∧ s' ≤ d) ∧ (d ≤ 0 → d ≤ s' ∧ s' ≤ 0)) :
    d ^ 2 / 4 ≤ (d - ((1 - c) / 2 * s' + c / 2 * s)) ^ 2 := by
  rcases le_total 0 d with h | h
  · obtain ⟨a1, a2⟩ := hs.1 h
    obtain ⟨b1, b2⟩ := hs'.1 h
    have m1 : (1 - c) / 2 * s' + c / 2 * s ≤ d / 2 := by nlinarith
    have m2 : 0 ≤ (1 - c) / 2 * s' + c / 2 * s := by nlinarith
    nlinarith
  · obtain ⟨a1, a2⟩ := hs.2 h
    obtain ⟨b1, b2⟩ := hs'.2 h
    have m1 : d / 2 ≤ (1 - c) / 2 * s' + c / 2 * s := by nlinarith
    have m2 : (1 - c) / 2 * s' + c / 2 * s ≤ 0 := by nlinarith
    nlinarith

end OMA.P244

open OMA.S_mo_331764 in
theorem OMA.solution : type_of% @OMA.S_mo_331764.main := by
  intro n c hc0 hc1 u
  let A : ZMod (n + 1) → ℝ := fun j => u j + (1 - c) / 2 * S_mo_331764.slope u j
  let B : ZMod (n + 1) → ℝ := fun j => u j - c / 2 * S_mo_331764.slope u j
  let R : ZMod (n + 1) → ℝ := fun j => (1 - c) * B j ^ 2 - c * (1 - c) / 4 * (jump u j) ^ 2
  have key : ∀ i, (step c u i) ^ 2 ≤ c * A (i - 1) ^ 2 + R i := by
    intro i
    have hs : (0 ≤ jump u i → 0 ≤ S_mo_331764.slope u i ∧ S_mo_331764.slope u i ≤ jump u i) ∧
        (jump u i ≤ 0 → jump u i ≤ S_mo_331764.slope u i ∧ S_mo_331764.slope u i ≤ 0) := OMA.P244.mm_b _ _
    have hs' : (0 ≤ jump u i → 0 ≤ S_mo_331764.slope u (i - 1) ∧ S_mo_331764.slope u (i - 1) ≤ jump u i) ∧
        (jump u i ≤ 0 → jump u i ≤ S_mo_331764.slope u (i - 1) ∧ S_mo_331764.slope u (i - 1) ≤ 0) := by
      have e : S_mo_331764.slope u (i - 1) = minmod (jump u i) (jump u (i - 1)) := by
        unfold S_mo_331764.slope
        rw [sub_add_cancel, OMA.P244.mm_comm]
      rw [e]
      exact OMA.P244.mm_b _ _
    have hb := OMA.P244.sq_bd c (jump u i) (S_mo_331764.slope u i) (S_mo_331764.slope u (i - 1)) hc0 hc1 hs hs'
    have hj : jump u i = u i - u (i - 1) := rfl
    have e2 : c * A (i - 1) ^ 2 + R i - (step c u i) ^ 2 =
        c * (1 - c) * ((jump u i - ((1 - c) / 2 * S_mo_331764.slope u (i - 1) + c / 2 * S_mo_331764.slope u i)) ^ 2
          - jump u i ^ 2 / 4) := by
      simp only [A, R, B, step, hj]
      ring
    have : 0 ≤ c * (1 - c) := mul_nonneg hc0 (by linarith)
    nlinarith
  have key2 : ∀ i, c * A i ^ 2 + R i ≤ u i ^ 2 := by
    intro i
    have hs : (0 ≤ jump u i → 0 ≤ S_mo_331764.slope u i ∧ S_mo_331764.slope u i ≤ jump u i) ∧
        (jump u i ≤ 0 → jump u i ≤ S_mo_331764.slope u i ∧ S_mo_331764.slope u i ≤ 0) := OMA.P244.mm_b _ _
    have hsq : S_mo_331764.slope u i ^ 2 ≤ jump u i ^ 2 := by
      rcases le_total 0 (jump u i) with h | h
      · obtain ⟨a1, a2⟩ := hs.1 h
        nlinarith
      · obtain ⟨a1, a2⟩ := hs.2 h
        nlinarith
    have e : c * A i ^ 2 + R i = u i ^ 2 + c * (1 - c) / 4 * (S_mo_331764.slope u i ^ 2 - jump u i ^ 2) := by
      simp only [A, R, B]
      ring
    have : 0 ≤ c * (1 - c) := mul_nonneg hc0 (by linarith)
    nlinarith
  calc (∑ i, (step c u i) ^ 2) ≤ ∑ i, (c * A (i - 1) ^ 2 + R i) := Finset.sum_le_sum (fun i _ => key i)
    _ = ∑ i, (c * A i ^ 2 + R i) := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
      congr 1
      exact (Equiv.subRight (1 : ZMod (n + 1))).sum_comp (fun j => c * A j ^ 2)
    _ ≤ ∑ i, (u i) ^ 2 := Finset.sum_le_sum (fun i _ => key2 i)

