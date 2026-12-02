import OMAStatements.S_mo_434028
import Mathlib

theorem decomp_259 (s : Finset ℕ) :
    ∑ n ∈ s, (⟨-1, 1⟩ : GaussianInt) ^ n = (if 0 ∈ s then 1 else 0) +
      (⟨-1, 1⟩ : GaussianInt) * ∑ n ∈ s.preimage Nat.succ Nat.succ_injective.injOn,
        (⟨-1, 1⟩ : GaussianInt) ^ n := by
  rw [← Finset.sum_filter_add_sum_filter_not s (fun n => n = 0), Finset.filter_eq']
  congr 1
  · split_ifs <;> simp
  · have hm : s.filter (fun n => ¬ n = 0) =
        (s.preimage Nat.succ Nat.succ_injective.injOn).map ⟨Nat.succ, Nat.succ_injective⟩ := by
      ext n
      cases n with
      | zero => simp
      | succ m => simp
    rw [hm, Finset.sum_map, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    simp [pow_succ, mul_comm]

theorem par_259 (w : GaussianInt) :
    ((⟨-1, 1⟩ : GaussianInt) * w).re + ((⟨-1, 1⟩ : GaussianInt) * w).im = -2 * w.im := by
  simp; ring

theorem uniq_259 (N : ℕ) : ∀ s t : Finset ℕ, s ⊆ Finset.range N → t ⊆ Finset.range N →
    ∑ n ∈ s, (⟨-1, 1⟩ : GaussianInt) ^ n = ∑ n ∈ t, (⟨-1, 1⟩ : GaussianInt) ^ n → s = t := by
  induction N with
  | zero =>
    intro s t hs ht _
    rw [Finset.range_zero, Finset.subset_empty] at hs ht
    rw [hs, ht]
  | succ N ih =>
    intro s t hs ht h
    rw [decomp_259 s, decomp_259 t] at h
    have hre := congrArg (fun z : GaussianInt => z.re + z.im) h
    have h0 : (0 ∈ s ↔ 0 ∈ t) := by
      by_cases a : 0 ∈ s <;> by_cases b : 0 ∈ t <;> simp only [a, b, if_true, if_false] at hre ⊢
      · simp only [Zsqrtd.re_add, Zsqrtd.im_add, Zsqrtd.re_one, Zsqrtd.im_one, Zsqrtd.re_zero,
          Zsqrtd.im_zero] at hre
        have e1 := par_259 (∑ n ∈ s.preimage Nat.succ Nat.succ_injective.injOn, (⟨-1, 1⟩ : GaussianInt) ^ n)
        have e2 := par_259 (∑ n ∈ t.preimage Nat.succ Nat.succ_injective.injOn, (⟨-1, 1⟩ : GaussianInt) ^ n)
        omega
      · simp only [Zsqrtd.re_add, Zsqrtd.im_add, Zsqrtd.re_one, Zsqrtd.im_one, Zsqrtd.re_zero,
          Zsqrtd.im_zero] at hre
        have e1 := par_259 (∑ n ∈ s.preimage Nat.succ Nat.succ_injective.injOn, (⟨-1, 1⟩ : GaussianInt) ^ n)
        have e2 := par_259 (∑ n ∈ t.preimage Nat.succ Nat.succ_injective.injOn, (⟨-1, 1⟩ : GaussianInt) ^ n)
        omega
    have hif : (if 0 ∈ s then (1 : GaussianInt) else 0) = (if 0 ∈ t then 1 else 0) := by
      by_cases a : 0 ∈ s
      · rw [if_pos a, if_pos (h0.1 a)]
      · rw [if_neg a, if_neg (fun b => a (h0.2 b))]
    rw [hif, add_right_inj] at h
    have hB : (⟨-1, 1⟩ : GaussianInt) ≠ 0 := by decide
    have hp := ih _ _ ?_ ?_ (mul_left_cancel₀ hB h)
    · ext n
      cases n with
      | zero => exact h0
      | succ m =>
        have := congrArg (fun u : Finset ℕ => m ∈ u) hp
        simpa using this
    · intro n hn
      simp only [Finset.mem_preimage] at hn
      have := hs hn
      simp only [Finset.mem_range] at this ⊢
      omega
    · intro n hn
      simp only [Finset.mem_preimage] at hn
      have := ht hn
      simp only [Finset.mem_range] at this ⊢
      omega

theorem build_259 (t : Finset ℕ) (e : Bool) :
    ∑ n ∈ (if e then insert 0 (t.map ⟨Nat.succ, Nat.succ_injective⟩) else t.map ⟨Nat.succ, Nat.succ_injective⟩),
      (⟨-1, 1⟩ : GaussianInt) ^ n =
      (if e then 1 else 0) + (⟨-1, 1⟩ : GaussianInt) * ∑ n ∈ t, (⟨-1, 1⟩ : GaussianInt) ^ n := by
  have hm : ∑ n ∈ t.map ⟨Nat.succ, Nat.succ_injective⟩, (⟨-1, 1⟩ : GaussianInt) ^ n =
      (⟨-1, 1⟩ : GaussianInt) * ∑ n ∈ t, (⟨-1, 1⟩ : GaussianInt) ^ n := by
    rw [Finset.sum_map, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    simp [pow_succ, mul_comm]
  cases e
  · simp [hm]
  · have h0 : (0 : ℕ) ∉ t.map ⟨Nat.succ, Nat.succ_injective⟩ := by simp
    simp only [if_true]
    rw [Finset.sum_insert h0, hm, pow_zero]

theorem exist_259 (M : ℕ) : ∀ z : GaussianInt, z.re ^ 2 + z.im ^ 2 < M →
    ∃ s : Finset ℕ, ∑ n ∈ s, (⟨-1, 1⟩ : GaussianInt) ^ n = z := by
  induction M with
  | zero =>
    intro z hz
    push_cast at hz
    nlinarith [sq_nonneg z.re, sq_nonneg z.im]
  | succ M ih =>
    intro z hz
    obtain ⟨a, b⟩ := z
    simp only at hz
    obtain ⟨k, hk | hk⟩ := Int.even_or_odd' (a + b)
    · -- even case
      by_cases hz0 : a = 0 ∧ b = 0
      · exact ⟨∅, by rw [hz0.1, hz0.2]; rfl⟩
      have hlt : (b - k) ^ 2 + (-k) ^ 2 < a ^ 2 + b ^ 2 := by
        have : a = 2 * k - b := by omega
        subst this
        by_contra hc
        have h1 : k ^ 2 + (k - b) ^ 2 ≤ 0 := by nlinarith
        have h2 : k = 0 := by nlinarith [sq_nonneg k, sq_nonneg (k - b)]
        have h3 : b = 0 := by subst h2; nlinarith [sq_nonneg b]
        exact hz0 ⟨by omega, h3⟩
      obtain ⟨t, ht⟩ := ih ⟨b - k, -k⟩ (by simp only; omega)
      refine ⟨_, (build_259 t false).trans ?_⟩
      rw [ht]
      ext <;> simp <;> omega
    · by_cases hlt : (b - k) ^ 2 + (-k) ^ 2 < a ^ 2 + b ^ 2
      · obtain ⟨t, ht⟩ := ih ⟨b - k, -k⟩ (by simp only; omega)
        refine ⟨_, (build_259 t true).trans ?_⟩
        rw [ht]
        ext <;> simp <;> omega
      · have ha : a = 2 * k + 1 - b := by omega
        subst ha
        have hk1 : -3 ≤ k ∧ k ≤ 1 := by
          constructor <;> nlinarith [sq_nonneg (k - b), sq_nonneg (k + 1), sq_nonneg (b - 1), sq_nonneg (k - b + 1)]
        have hb1 : -3 ≤ b ∧ b ≤ 3 := by
          constructor <;> nlinarith [sq_nonneg (k - b), sq_nonneg (k + 1), sq_nonneg (b - 1), sq_nonneg (k - b + 1)]
        obtain ⟨hk1, hk2⟩ := hk1
        obtain ⟨hb1, hb2⟩ := hb1
        interval_cases k <;> interval_cases b <;> norm_num at hlt <;>
          first
          | exact ⟨{0, 2, 3, 4}, by decide⟩
          | exact ⟨{0, 1}, by decide⟩
          | exact ⟨{0, 1, 2}, by decide⟩
          | exact ⟨{0, 1, 2, 3, 4}, by decide⟩
          | exact ⟨{0, 1, 3, 5, 6, 7}, by decide⟩

theorem OMA.solution : type_of% @OMA.S_mo_434028.main := by
  intro z
  obtain ⟨s, hs⟩ := exist_259 ((z.re ^ 2 + z.im ^ 2).toNat + 1) z (by
    have := Int.self_le_toNat (z.re ^ 2 + z.im ^ 2)
    push_cast; omega)
  refine ⟨s, hs, fun t ht => ?_⟩
  obtain ⟨N, hN⟩ : ∃ N, s ⊆ Finset.range N ∧ t ⊆ Finset.range N :=
    ⟨max (s.sup id + 1) (t.sup id + 1),
      fun n hn => by
        have := Finset.le_sup (f := id) hn
        simp only [Finset.mem_range, id] at this ⊢; omega,
      fun n hn => by
        have := Finset.le_sup (f := id) hn
        simp only [Finset.mem_range, id] at this ⊢; omega⟩
  exact uniq_259 N t s hN.2 hN.1 (ht.trans hs.symm)
