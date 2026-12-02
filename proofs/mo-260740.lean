import OMAStatements.S_mo_260740
import Mathlib

open OMA.S_mo_260740 Finset

namespace NakCount

lemma multiple {n s : ℕ} (hn : 0 < n) (hs : 0 < s) (hu : s ≤ n + n) :
    s % n = 0 ↔ s = n ∨ s = n + n := by
  constructor
  · intro h
    obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero h
    have hle : n * k ≤ n * 2 := by omega
    have hk' : k ≤ 2 := Nat.le_of_mul_le_mul_left hle hn
    interval_cases k <;> simp_all [Nat.mul_two]
  · rintro (rfl | rfl) <;> simp

lemma row {n i : ℕ} (hn : 0 < n) (hi : i ∈ Icc 1 (n - 1)) :
    ((Icc 2 (n + 1)).filter fun a =>
      ∀ k : ℕ, k < 2 → ((syzygy n i a)^[k] (i,a)).1 ≠ 0).card = n - 1 := by
  classical
  obtain ⟨hi₀, hi₁⟩ := mem_Icc.mp hi
  let bad := if i + 1 = n then n + 1 else n - i
  have hb : bad ∈ Icc 2 (n + 1) := by
    rw [mem_Icc]
    dsimp [bad]
    split <;> omega
  have hrow : ((Icc 2 (n + 1)).filter fun a =>
      ∀ k : ℕ, k < 2 → ((syzygy n i a)^[k] (i,a)).1 ≠ 0) = (Icc 2 (n + 1)).erase bad := by
    ext a
    rw [mem_filter, mem_erase]
    by_cases ha : a ∈ Icc 2 (n + 1)
    · obtain ⟨ha₀, ha₁⟩ := mem_Icc.mp ha
      simp only [ha, true_and, and_true]
      have hm : (i + a) % n = 0 ↔ a = bad := by
        rw [multiple hn (by omega) (by omega)]
        dsimp [bad]
        split <;> omega
      refine Iff.trans ?_ (not_congr hm)
      constructor
      · exact fun h => h 1 (by decide)
      · intro h k hk
        interval_cases k
        · exact Nat.ne_of_gt hi₀
        · exact h
    · simp [ha]
  rw [hrow, card_erase_of_mem hb, Nat.card_Icc]
  omega

end NakCount

theorem OMA.solution : type_of% @OMA.S_mo_260740.main := by
  classical
  intro n hn
  unfold countAtLeastTwo
  rw [Finset.card_filter, Finset.sum_product]
  calc
    _ = ∑ _i ∈ Icc 1 (n - 1), (n - 1) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [← Finset.card_filter]
      exact NakCount.row hn hi
    _ = _ := by simp [Nat.card_Icc, pow_two]
