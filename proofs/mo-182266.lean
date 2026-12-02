import OMAStatements.S_mo_182266
import Mathlib

namespace OMA.W287_182266

open OMA.S_mo_182266

theorem choose_mono_half {m r s : ℕ} (hr : r ≤ s) (hs : s ≤ m / 2) :
    m.choose r ≤ m.choose s := by
  induction s, hr using Nat.le_induction with
  | base => exact le_rfl
  | succ s _ ih =>
    exact le_trans (ih (by omega)) (Nat.choose_le_succ_of_lt_half_left (by omega))

theorem choose_mid {m a c : ℕ} (hac : a ≤ c) (hc : c ≤ m - a) (ha : 2 * a ≤ m) :
    m.choose a ≤ m.choose c := by
  by_cases h : c ≤ m / 2
  · exact choose_mono_half hac h
  · rw [← Nat.choose_symm (show c ≤ m by omega)]
    exact choose_mono_half (by omega) (by omega)

theorem sum_dc {v : ℕ} [NeZero v] (D : Finset (ZMod v)) :
    ∑ b : ZMod v, differenceCount D b = D.card * D.card := by
  unfold differenceCount
  simp_rw [Finset.card_filter]
  rw [Finset.sum_comm]
  have : ∀ a ∈ D, (∑ b : ZMod v, if a + b ∈ D then 1 else 0) = D.card := by
    intro a _
    rw [← Finset.card_filter]
    apply Finset.card_nbij' (fun b => a + b) (fun c => c - a)
    · intro b hb
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hb
      exact hb
    · intro c hc
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq]
      simpa using hc
    · intro b _; simp
    · intro c _; simp
  rw [Finset.sum_congr rfl this, Finset.sum_const, smul_eq_mul]

theorem rel {v n : ℕ} [NeZero v] (D : Finset (ZMod v)) (hD : D ∈ ofOrder v n) :
    n ≤ D.card ∧ D.card ≤ v ∧ D.card * (v - D.card) = n * (v - 1) := by
  unfold ofOrder at hD
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hD
  obtain ⟨hn, hb⟩ := hD
  have hkv : D.card ≤ v := by
    have := Finset.card_le_univ D
    rwa [ZMod.card] at this
  have hs := sum_dc D
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod v))] at hs
  have h0 : differenceCount D 0 = D.card := by
    unfold differenceCount; simp
  rw [h0, Finset.sum_congr rfl (fun b hbm => hb b (Finset.ne_of_mem_erase hbm)),
    Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ, ZMod.card] at hs
  refine ⟨hn, hkv, ?_⟩
  have hv : 1 ≤ v := Nat.one_le_iff_ne_zero.mpr (NeZero.ne v)
  zify [hn, hkv, hv] at hs ⊢
  linear_combination hs

end OMA.W287_182266

theorem OMA.solution : type_of% @OMA.S_mo_182266.main := by
  intro v n _
  split_ifs with hv
  · subst hv
    calc (OMA.S_mo_182266.ofOrder 1 n).card ≤ (Finset.univ : Finset (Finset (ZMod 1))).card :=
          Finset.card_le_univ _
      _ = 2 := by rw [Finset.card_univ, Fintype.card_finset, ZMod.card]; norm_num
  · have hv2 : 2 ≤ v := by
      have := NeZero.ne v
      omega
    rcases (OMA.S_mo_182266.ofOrder v n).eq_empty_or_nonempty with hS | ⟨D0, hD0⟩
    · rw [hS]; simp
    obtain ⟨-, hk0, h0⟩ := OMA.W287_182266.rel D0 hD0
    set k0 := D0.card
    obtain ⟨a, ha2, ha⟩ : ∃ a, 2 * a ≤ v ∧ a * (v - a) = n * (v - 1) := by
      by_cases h : 2 * k0 ≤ v
      · exact ⟨k0, h, h0⟩
      · refine ⟨v - k0, by omega, ?_⟩
        rw [← h0, Nat.sub_sub_self hk0, mul_comm]
    have hsub : OMA.S_mo_182266.ofOrder v n ⊆
        Finset.powersetCard a Finset.univ ∪ Finset.powersetCard (v - a) Finset.univ := by
      intro D hD
      obtain ⟨-, hk, h⟩ := OMA.W287_182266.rel D hD
      have e : ((D.card : ℤ) - a) * ((v : ℤ) - D.card - a) = 0 := by
        have h' : D.card * (v - D.card) = a * (v - a) := by rw [h, ha]
        zify [hk, (show a ≤ v by omega)] at h'
        linear_combination h'
      rw [Finset.mem_union, Finset.mem_powersetCard, Finset.mem_powersetCard]
      rcases mul_eq_zero.mp e with e | e
      · left; exact ⟨Finset.subset_univ _, by omega⟩
      · right; exact ⟨Finset.subset_univ _, by omega⟩
    have hc := Finset.card_le_card hsub
    by_cases hmid : 2 * a = v
    · -- then a = 1, v = 2, n = 1
      have hva : v - a = a := by omega
      rw [hva, Finset.union_self, Finset.card_powersetCard, Finset.card_univ, ZMod.card] at hc
      have ha1 : 1 ≤ a := by omega
      have e : ((2 * a - 1 : ℤ)) * (4 * n - 2 * a - 1) = 1 := by
        have h' := ha
        zify [(show a ≤ v by omega), (show 1 ≤ v by omega)] at h'
        have hv' : (v : ℤ) = 2 * a := by exact_mod_cast hmid.symm
        rw [hv'] at h'
        linear_combination (-4 : ℤ) * h'
      rcases Int.eq_one_or_neg_one_of_mul_eq_one e with e1 | e1
      · have : a = 1 := by omega
        subst this
        have : v = 2 := by omega
        subst this
        have : n = 1 := by simp at ha; omega
        subst this
        simpa using hc
      · omega
    · have hav : 2 * a + 1 ≤ v := by omega
      have h1 : a ≤ 2 * n := by
        by_contra hcon
        push Not at hcon
        have hm : n * (v - 1) * 2 < a * (v - 1) :=
          by rw [mul_assoc, mul_comm (v - 1) 2, ← mul_assoc]
             exact Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
        rw [← ha] at hm
        have : a * (v - 1) ≤ a * (v - a) * 2 := by
          rw [mul_assoc]; exact Nat.mul_le_mul_left a (by omega)
        omega
      have h2 : 2 * n ≤ v - a := by
        by_contra hcon
        push Not at hcon
        have hm : (v - a) * (v - 1) < 2 * n * (v - 1) :=
          Nat.mul_lt_mul_of_pos_right hcon (by omega)
        have : 2 * n * (v - 1) = 2 * (a * (v - a)) := by rw [ha]; ring
        rw [this] at hm
        have : 2 * (a * (v - a)) ≤ (v - a) * (v - 1) := by
          rw [← mul_assoc, mul_comm (2 * a)]
          exact Nat.mul_le_mul_left _ (by omega)
        omega
      have hch := OMA.W287_182266.choose_mid h1 h2 ha2
      refine le_trans hc (le_trans (Finset.card_union_le _ _) ?_)
      rw [Finset.card_powersetCard, Finset.card_powersetCard, Finset.card_univ, ZMod.card,
        Nat.choose_symm (by omega)]
      omega
