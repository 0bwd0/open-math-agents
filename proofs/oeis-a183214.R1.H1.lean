import OMAReductions.R_oeis_a183214_R1
import Mathlib

-- Step oeis-a183214.R1.H1: hypothesis H1 of reduction oeis-a183214.R1

/-!
Finite part `n ≤ 10000`, by a bitmask dynamic program checked in the kernel. Bit `n` of
`AA j` is set when `n ≤ 10000` is a sum of at most `j` squares of primes `≤ 100`
(`AA (j + 1)` ors in the shifts of `AA j` by every `p ^ 2`). Soundness: a set bit of `AA j`
gives a representation with at most `j` primes. The kernel checks that one more step does
not change `AA 8` (closure). Completeness: by induction on a representing list, its sum
(at most `10000`, so all its primes are `≤ 100`) has its bit set in `AA 8`.
-/

namespace O10A183214
open OMA.S_oeis_a183214

def go (n : ℕ) : ℕ → ℕ → Bool
  | _, 0 => true
  | d, f+1 => if n < d*d then true else if n % d = 0 then false else go n (d+1) f

lemma go_spec (n : ℕ) : ∀ f d, 1 ≤ d → n < (d+f)*(d+f) →
    (go n d f = true ↔ ∀ m, d ≤ m → m*m ≤ n → ¬ m ∣ n) := by
  intro f
  induction f with
  | zero =>
    intro d hd h
    simp only [Nat.add_zero] at h
    simp only [go, true_iff]
    intro m hm hmm
    have : d*d ≤ m*m := Nat.mul_le_mul hm hm
    omega
  | succ f ih =>
    intro d hd h
    simp only [go]
    by_cases h1 : n < d*d
    · simp only [h1, if_true, true_iff]
      intro m hm hmm
      have : d*d ≤ m*m := Nat.mul_le_mul hm hm
      omega
    · simp only [h1, if_false]
      by_cases h2 : n % d = 0
      · simp only [h2, if_true]
        simp only [Bool.false_eq_true, false_iff, not_forall, not_not]
        exact ⟨d, le_rfl, by omega, Nat.dvd_of_mod_eq_zero h2⟩
      · simp only [h2, if_false]
        rw [ih (d+1) (by omega) (by rw [show d+1+f = d+(f+1) by omega]; exact h)]
        constructor
        · intro H m hm hmm
          rcases Nat.eq_or_lt_of_le hm with e | e
          · subst e; intro hd'; exact h2 (Nat.mod_eq_zero_of_dvd hd')
          · exact H m e hmm
        · intro H m hm hmm
          exact H m (by omega) hmm

def ptest (n : ℕ) : Bool := 2 ≤ n && go n 2 n

lemma ptest_iff (n : ℕ) : ptest n = true ↔ n.Prime := by
  rw [Nat.prime_def_le_sqrt, ptest, Bool.and_eq_true, decide_eq_true_iff,
    go_spec n n 2 (by norm_num) (by nlinarith)]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun m hm hs => h2 m hm (Nat.le_sqrt.mp hs)⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun m hm hs => h2 m hm (Nat.le_sqrt.mpr hs)⟩

def PL : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71,
  73, 79, 83, 89, 97]

def fold (A acc : ℕ) (L : List ℕ) : ℕ := L.foldl (fun acc p => acc ||| (A <<< (p ^ 2))) acc

def stepF (A : ℕ) : ℕ := fold A A PL &&& (2 ^ 10001 - 1)

def AA : ℕ → ℕ
  | 0 => 1
  | j + 1 => stepF (AA j)

theorem closed : stepF (AA 8) = AA 8 := by decide +kernel

theorem bit0 : (AA 8).testBit 0 = true := by decide +kernel

theorem PL_prime : PL.all ptest = true := by decide +kernel

theorem PL_complete : (List.range 101).all (fun p => !ptest p || PL.contains p) = true := by
  decide +kernel

lemma fold_sound (A n : ℕ) : ∀ (L : List ℕ) (acc : ℕ), (fold A acc L).testBit n = true →
    acc.testBit n = true ∨ ∃ p ∈ L, p ^ 2 ≤ n ∧ A.testBit (n - p ^ 2) = true := by
  intro L
  induction L with
  | nil => intro acc h; exact Or.inl h
  | cons p t ih =>
    intro acc h
    simp only [fold, List.foldl_cons] at h
    rcases ih _ h with h1 | ⟨q, hq, hq2, hq3⟩
    · rw [Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true, Bool.and_eq_true,
        decide_eq_true_eq] at h1
      rcases h1 with h1 | ⟨h1, h2⟩
      · exact Or.inl h1
      · exact Or.inr ⟨p, List.mem_cons_self, h1, h2⟩
    · exact Or.inr ⟨q, List.mem_cons_of_mem _ hq, hq2, hq3⟩

lemma fold_mono (A n : ℕ) : ∀ (L : List ℕ) (acc : ℕ), acc.testBit n = true →
    (fold A acc L).testBit n = true := by
  intro L
  induction L with
  | nil => intro acc h; exact h
  | cons p t ih =>
    intro acc h
    simp only [fold, List.foldl_cons]
    apply ih
    rw [Nat.testBit_or, h, Bool.true_or]

lemma fold_hit (A n : ℕ) : ∀ (L : List ℕ) (acc p : ℕ), p ∈ L → p ^ 2 ≤ n →
    A.testBit (n - p ^ 2) = true → (fold A acc L).testBit n = true := by
  intro L
  induction L with
  | nil => intro acc p hp; simp at hp
  | cons q t ih =>
    intro acc p hp h1 h2
    simp only [fold, List.foldl_cons]
    rcases List.mem_cons.mp hp with rfl | hp
    · apply fold_mono
      rw [Nat.testBit_or, Nat.testBit_shiftLeft, h2]
      simp [h1]
    · exact ih _ p hp h1 h2

lemma sound : ∀ j n, (AA j).testBit n = true → ∃ k, k ≤ j ∧ Rep n k := by
  intro j
  induction j with
  | zero =>
    intro n h
    rw [AA, Nat.testBit_one_eq_true_iff_self_eq_zero] at h
    subst h
    exact ⟨0, le_rfl, [], rfl, by simp, rfl⟩
  | succ j ih =>
    intro n h
    rw [AA, stepF, Nat.testBit_and, Bool.and_eq_true] at h
    rcases fold_sound _ n PL _ h.1 with h1 | ⟨p, hp, hp2, hp3⟩
    · obtain ⟨k, hk, hr⟩ := ih n h1
      exact ⟨k, by omega, hr⟩
    · obtain ⟨k, hk, l, hl, hlp, hls⟩ := ih _ hp3
      have hpp : p.Prime := (ptest_iff p).mp (List.all_eq_true.mp PL_prime p hp)
      refine ⟨k + 1, by omega, p :: l, by simp [hl], ?_, ?_⟩
      · intro q hq
        rcases List.mem_cons.mp hq with rfl | hq
        · exact hpp
        · exact hlp q hq
      · simp only [List.map_cons, List.sum_cons, hls]
        omega

lemma complete : ∀ l : List ℕ, (∀ p ∈ l, p.Prime) → (l.map (fun p => p ^ 2)).sum ≤ 10000 →
    (AA 8).testBit (l.map (fun p => p ^ 2)).sum = true := by
  intro l
  induction l with
  | nil => intro _ _; exact bit0
  | cons p t ih =>
    intro hp hs
    simp only [List.map_cons, List.sum_cons] at hs ⊢
    have ht := ih (fun q hq => hp q (List.mem_cons_of_mem _ hq)) (by omega)
    have hpp := hp p List.mem_cons_self
    have hp100 : p < 101 := by
      have h1 : p ^ 2 ≤ 10000 := by omega
      by_contra hc
      have h2 := Nat.pow_le_pow_left (show 101 ≤ p by omega) 2
      norm_num at h2
      omega
    have hpL : p ∈ PL := by
      have := List.all_eq_true.mp PL_complete p (List.mem_range.mpr hp100)
      rw [(ptest_iff p).mpr hpp] at this
      simpa using this
    rw [← closed, stepF, Nat.testBit_and, Nat.testBit_two_pow_sub_one, Bool.and_eq_true,
      decide_eq_true_eq]
    refine ⟨fold_hit _ _ PL _ p hpL (by omega) ?_, by omega⟩
    rw [show p ^ 2 + (t.map (fun p => p ^ 2)).sum - p ^ 2 = (t.map (fun p => p ^ 2)).sum by omega]
    exact ht

end O10A183214

theorem OMA.solution : OMA.R_oeis_a183214_R1.H1 := by
  unfold OMA.R_oeis_a183214_R1.H1
  rintro n hn ⟨k, l, hl, hlp, hls⟩
  subst hls
  exact O10A183214.sound 8 _ (O10A183214.complete l hlp hn)
