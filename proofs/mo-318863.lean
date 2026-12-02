import OMAStatements.S_mo_318863
import Mathlib

namespace OMA.S_mo_318863

open Finset

private theorem w_main : ∀ (n : ℕ) (A : Finset (Finset (Fin n))),
    IsAntichain (· ⊆ ·) (A : Set (Finset (Fin n))) →
    ∑ s : Finset (Fin n), weight A s ≤ 1 := by
  intro n A hA
  classical
  by_cases hAne : A.Nonempty
  · by_cases h0 : (∅ : Finset (Fin n)) ∈ A
    · have hAeq : A = {∅} := by
        ext s
        simp only [mem_singleton]
        constructor
        · intro hs
          by_contra hne
          exact hA h0 hs (Ne.symm hne) (empty_subset s)
        · rintro rfl; exact h0
      subst hAeq
      have hterm : ∀ s : Finset (Fin n), weight ({∅} : Finset (Finset (Fin n))) s =
          if s = ∅ then 1 else 0 := by
        intro s
        unfold weight
        by_cases hs : s = ∅
        · subst hs; simp
        · have hsnot : s ∉ ({∅} : Finset (Finset (Fin n))) := by simpa using hs
          simp only [hs, hsnot, ↓reduceIte]
          split_ifs with hfree
          · obtain ⟨-, t, ht, -, hcard, -⟩ := hfree
            simp only [mem_singleton] at ht
            subst ht
            have : s.card = 1 := by simpa using hcard.symm
            simp [this]
          · rfl
      simp [hterm]
    · obtain ⟨t0, ht0⟩ := hAne
      have ht0_ne : t0 ≠ ∅ := fun h => h0 (h ▸ ht0)
      have : Nonempty (Fin n) := by
        obtain ⟨x, _⟩ := nonempty_iff_ne_empty.mpr ht0_ne
        exact ⟨x⟩
      have hinf : AhlswedeZhang.infSum A = 1 :=
        AhlswedeZhang.infSum_eq_one ⟨t0, ht0⟩ h0
      rw [← hinf]
      unfold AhlswedeZhang.infSum
      refine sum_le_sum fun s _ => ?_
      simp only [Fintype.card_fin]
      unfold weight
      split_ifs with hsA hfree
      · have hsne : s ≠ ∅ := fun h => h0 (h ▸ hsA)
        have hspos : (0 : ℚ) < (s.card : ℚ) :=
          Nat.cast_pos.mpr (nonempty_iff_ne_empty.mpr hsne).card_pos
        rw [truncatedInf_of_isAntichain hA hsA, div_mul_cancel_left₀ hspos.ne']
      · obtain ⟨-, t, htA, hts, hcard, huniq⟩ := hfree
        have hmem_up : s ∈ upperClosure (A : Set (Finset (Fin n))) := ⟨t, htA, hts⟩
        have hfilt : {b ∈ A | b ≤ s} = {t} := by
          ext u
          simp only [mem_filter, mem_singleton]
          exact ⟨fun ⟨huA, hus⟩ => huniq u huA hus, fun h => h ▸ ⟨htA, hts⟩⟩
        have htrunc : truncatedInf A s = t := by
          rw [truncatedInf_of_mem hmem_up]
          simp [hfilt]
        rw [htrunc]
        have htc : t.card = s.card - 1 := by omega
        rw [htc]
      · positivity
  · rw [not_nonempty_iff_eq_empty] at hAne
    subst hAne
    have hzero : ∀ s : Finset (Fin n), weight (∅ : Finset (Finset (Fin n))) s = 0 := by
      intro s
      unfold weight
      have hnf : ¬ Free (∅ : Finset (Finset (Fin n))) s := by
        rintro ⟨-, t, ht, -⟩; simp at ht
      simp [hnf]
    simp [hzero]

end OMA.S_mo_318863

theorem OMA.solution : type_of% @OMA.S_mo_318863.main := OMA.S_mo_318863.w_main
