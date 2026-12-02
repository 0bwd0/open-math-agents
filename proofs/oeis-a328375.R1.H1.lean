import OMAReductions.R_oeis_a328375_R1

/-
Finite count for OEIS A328375, https://oeis.org/A328375.
Original statement credit: @eltociear. Reduction and prior numerical search:
@goldjoshua81-dev. This certifies H1 only, not the conjecture's open tail.
A zero table entry certifies nonoccurrence of 777; a positive entry t+1
certifies an occurrence at decimal position t. Negative certificates scan
windows of 18 decimal digits, advancing by 16 so no triple crosses a gap.
Each independent PLift certificate is checked by the Lean kernel. A separate
counting proof combines them; .down only extracts an already supplied proof.
-/

namespace Digits777

theorem digits_div_pow_suffix (n t : ℕ) :
    Nat.digits 10 (n / 10 ^ t) <:+ Nat.digits 10 n := by
  induction t generalizing n with
  | zero => simp
  | succ t ih =>
    rw [pow_succ', ← Nat.div_div_eq_div_mul]
    apply (ih (n / 10)).trans
    by_cases hn : n = 0
    · simp [hn]
    · rw [Nat.digits_eq_cons_digits_div (by decide) hn]
      exact List.suffix_cons _ _

theorem prefix_of_mod (q : ℕ) (hq : q % 1000 = 777) :
    [7, 7, 7] <+: Nat.digits 10 q := by
  have hq0 : q ≠ 0 := by omega
  have hq1 : q / 10 ≠ 0 := by omega
  have hq2 : q / 10 / 10 ≠ 0 := by omega
  have h0 : q % 10 = 7 := by omega
  have h1 : q / 10 % 10 = 7 := by omega
  have h2 : q / 10 / 10 % 10 = 7 := by omega
  rw [Nat.digits_eq_cons_digits_div (by decide) hq0,
    Nat.digits_eq_cons_digits_div (by decide) hq1,
    Nat.digits_eq_cons_digits_div (by decide) hq2, h0, h1, h2]
  exact ⟨_, rfl⟩

theorem has777_of_div_mod (n t : ℕ) (h : (n / 10 ^ t) % 1000 = 777) :
    [7, 7, 7] <:+: (Nat.digits 10 n).reverse := by
  have hi := (prefix_of_mod _ h).isInfix.trans (digits_div_pow_suffix n t).isInfix
  simpa using hi.reverse

end Digits777


namespace A328375Count
def Decimal777 (n : ℕ) : Prop := [7,7,7] <:+: (Nat.digits 10 n).reverse

instance (n : ℕ) : Decidable (Decimal777 n) := List.decidableInfix _ _

def avoids777 : ℕ → ℕ → Bool
  | _, 0 => true
  | 0, _ => false
  | f + 1, n => decide (n % 1000 ≠ 777) && avoids777 f (n / 10)
def avoidChunks : ℕ → ℕ → Bool
  | _, 0 => true
  | 0, _ => false
  | f + 1, n => avoids777 30 (n % 10 ^ 18) && avoidChunks f (n / 10 ^ 16)
def checkEntry (n t : ℕ) : Bool :=
  if t = 0 then avoidChunks 2000 n
  else decide ((n / 10^(t-1)) % 1000 = 777)

def checkEntries : ℕ → List ℕ → Bool
  | _, [] => true
  | n, t :: ts => checkEntry n t && checkEntries (2*n) ts

def positiveCount : List ℕ → ℕ
  | [] => 0
  | t :: ts => positiveCount ts + if t = 0 then 0 else 1


end A328375Count
namespace A328375Count

theorem mod_eq_of_prefix {n : ℕ} (h : [7, 7, 7] <+: Nat.digits 10 n) :
    n % 1000 = 777 := by
  obtain ⟨ds, hds⟩ := h
  have he := congrArg (Nat.ofDigits 10) hds
  rw [Nat.ofDigits_append, Nat.ofDigits_digits] at he
  norm_num [Nat.ofDigits] at he
  omega

theorem avoids777_sound {f n : ℕ} (h : avoids777 f n = true) : ¬ Decimal777 n := by
  induction f generalizing n with
  | zero =>
    by_cases hn : n = 0
    · simp [hn, Decimal777]
    · simp [avoids777] at h
  | succ f ih =>
    by_cases hn : n = 0
    · simp [hn, Decimal777]
    have hc : n % 1000 ≠ 777 ∧ avoids777 f (n / 10) = true := by
      simpa only [avoids777, hn, Bool.and_eq_true, decide_eq_true_eq] using h
    intro hd
    have hi : [7, 7, 7] <:+: Nat.digits 10 n := by
      simpa only [Decimal777, List.reverse_cons, List.reverse_nil,
        List.nil_append, List.cons_append, List.reverse_reverse] using hd.reverse
    rw [Nat.digits_eq_cons_digits_div (by decide) hn] at hi
    rcases List.infix_cons_iff.mp hi with hp | ht
    · apply hc.1
      apply mod_eq_of_prefix
      rwa [Nat.digits_eq_cons_digits_div (by decide) hn]
    · apply ih hc.2
      simpa [Decimal777] using ht.reverse

end A328375Count

namespace A328375Count

theorem position_of_decimal777 {n : ℕ} (h : Decimal777 n) :
    ∃ t : ℕ, (n / 10 ^ t) % 1000 = 777 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n = 0
    · simp [hn, Decimal777] at h
    have hi : [7, 7, 7] <:+: Nat.digits 10 n := by
      simpa only [Decimal777, List.reverse_cons, List.reverse_nil,
        List.nil_append, List.cons_append, List.reverse_reverse] using h.reverse
    rw [Nat.digits_eq_cons_digits_div (by decide) hn] at hi
    rcases List.infix_cons_iff.mp hi with hp | ht
    · refine ⟨0, ?_⟩
      simp only [pow_zero, Nat.div_one]
      apply mod_eq_of_prefix
      rwa [Nat.digits_eq_cons_digits_div (by decide) hn]
    · have hsmall : n / 10 < n := Nat.div_lt_self (Nat.pos_of_ne_zero hn) (by decide)
      have hd : Decimal777 (n / 10) := by simpa [Decimal777] using ht.reverse
      obtain ⟨t, ht⟩ := ih (n / 10) hsmall hd
      refine ⟨t + 1, ?_⟩
      rw [pow_succ', ← Nat.div_div_eq_div_mul]
      exact ht

end A328375Count

namespace A328375Count

lemma window_mod_general (n j k : ℕ) (h : j + 3 ≤ k) :
    ((n % 10 ^ k) / 10 ^ j) % 1000 = (n / 10 ^ j) % 1000 := by
  have hdvd : 10 ^ j * 1000 ∣ 10 ^ k := by
    rw [show (1000 : ℕ) = 10 ^ 3 from rfl, ← pow_add]
    exact pow_dvd_pow 10 h
  rw [← Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd n hdvd,
    Nat.mod_mul_right_div_self]

lemma window_mod_eighteen (n j : ℕ) (hj : j < 16) :
    ((n % 10 ^ 18) / 10 ^ j) % 1000 = (n / 10 ^ j) % 1000 :=
  window_mod_general n j 18 (by omega)

end A328375Count

namespace A328375Count

theorem avoidChunks_sound {f n : ℕ} (h : avoidChunks f n = true) : ¬ Decimal777 n := by
  induction f generalizing n with
  | zero =>
    by_cases hn : n = 0
    · simp [hn, Decimal777]
    · simp [avoidChunks] at h
  | succ f ih =>
    by_cases hn : n = 0
    · simp [hn, Decimal777]
    have hc : avoids777 30 (n % 10 ^ 18) = true ∧
        avoidChunks f (n / 10 ^ 16) = true := by
      simpa only [avoidChunks, hn, Bool.and_eq_true] using h
    intro hd
    obtain ⟨t, ht⟩ := position_of_decimal777 hd
    by_cases hlt : t < 16
    · apply avoids777_sound hc.1
      apply Digits777.has777_of_div_mod (n % 10 ^ 18) t
      exact (window_mod_eighteen n t hlt).trans ht
    · apply ih hc.2
      apply Digits777.has777_of_div_mod (n / 10 ^ 16) (t - 16)
      rw [Nat.div_div_eq_div_mul, ← pow_add, Nat.add_sub_of_le (Nat.le_of_not_gt hlt)]
      exact ht

end A328375Count

namespace A328375Count

theorem entry_indicator (n t : ℕ) (h : checkEntry n t = true) :
    (if Decimal777 n then 1 else 0 : ℕ) = if t = 0 then 0 else 1 := by
  by_cases ht : t = 0
  · have ha : avoidChunks 2000 n = true := by simpa only [checkEntry, ht, if_pos] using h
    have h := avoidChunks_sound ha
    simp [ht, h]
  · have hm : (n / 10 ^ (t - 1)) % 1000 = 777 := by
      simpa only [checkEntry, ht, if_false, decide_eq_true_eq] using h
    have hp : Decimal777 n := Digits777.has777_of_div_mod n (t - 1) hm
    simp [ht, hp]

theorem count_from_entries (n : ℕ) (ts : List ℕ)
    (hv : checkEntries n ts = true) :
    Nat.count (fun j => Decimal777 (n * 2 ^ j)) ts.length = positiveCount ts := by
  induction ts generalizing n with
  | nil => simp [positiveCount]
  | cons t ts ih =>
    simp only [checkEntries, Bool.and_eq_true] at hv
    rw [List.length_cons, Nat.count_succ']
    have hf : (fun j => Decimal777 (n * 2 ^ (j + 1))) =
        (fun j => Decimal777 ((2 * n) * 2 ^ j)) := by
      funext j
      congr 1
      rw [pow_succ]
      ring
    simp only [hf, ih (2 * n) hv.2]
    simpa only [pow_zero, mul_one, positiveCount] using
      congrArg (positiveCount ts + ·) (entry_indicator n t hv.1)

theorem count_block {P : ℕ → Prop} [DecidablePred P]
    (hp : ∀ k, P k ↔ Decimal777 (2 ^ k))
    (start stop : ℕ) (ts : List ℕ)
    (hv : checkEntries (2 ^ start) ts = true)
    (hlen : ts.length = stop - start) (hle : start ≤ stop) :
    Nat.count P stop = Nat.count P start + positiveCount ts := by
  have heq : stop = start + ts.length := by omega
  rw [heq, Nat.count_add]
  congr 1
  calc
    Nat.count (fun k => P (start + k)) ts.length =
        Nat.count (fun k => Decimal777 ((2 ^ start) * 2 ^ k)) ts.length := by
      simp only [Nat.count_eq_card_filter_range]
      congr 1
      ext k
      simp only [Finset.mem_filter, Finset.mem_range, hp, pow_add]
    _ = positiveCount ts := count_from_entries _ _ hv

end A328375Count


namespace A328375Count

/-- Extend an already certified count by one independently checked row. -/
theorem count_next {P : ℕ → Prop} [DecidablePred P]
    (hp : ∀ k, P k ↔ Decimal777 (2 ^ k))
    {start total : ℕ} (ts : List ℕ)
    (hv : checkEntries (2 ^ start) ts = true)
    (hprev : Nat.count P start = total) :
    Nat.count P (start + ts.length) = total + positiveCount ts := by
  calc
    Nat.count P (start + ts.length) = Nat.count P start + positiveCount ts :=
      count_block hp start (start + ts.length) ts hv (by omega) (by omega)
    _ = total + positiveCount ts := congrArg (· + positiveCount ts) hprev

end A328375Count

namespace A328375Count

def r0 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v0 : PLift (checkEntries (2^0) r0 = true) :=
  ⟨by decide +kernel⟩

def r1 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1 : PLift (checkEntries (2^25) r1 = true) :=
  ⟨by decide +kernel⟩

def r2 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v2 : PLift (checkEntries (2^50) r2 = true) :=
  ⟨by decide +kernel⟩

def r3 : List ℕ := [20, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v3 : PLift (checkEntries (2^75) r3 = true) :=
  ⟨by decide +kernel⟩

def r4 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v4 : PLift (checkEntries (2^100) r4 = true) :=
  ⟨by decide +kernel⟩

def r5 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v5 : PLift (checkEntries (2^125) r5 = true) :=
  ⟨by decide +kernel⟩

def r6 : List ℕ := [0, 0, 18, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 36, 0, 0, 0, 0, 0, 0, 0, 0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v6 : PLift (checkEntries (2^150) r6 = true) :=
  ⟨by decide +kernel⟩

def r7 : List ℕ := [0, 0, 0, 0, 47, 0, 39, 0, 0, 0, 0, 0, 0, 0, 0, 0, 15, 0, 0, 13, 0, 0, 0, 0, 41]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v7 : PLift (checkEntries (2^175) r7 = true) :=
  ⟨by decide +kernel⟩

def r8 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v8 : PLift (checkEntries (2^200) r8 = true) :=
  ⟨by decide +kernel⟩

def r9 : List ℕ := [0, 0, 0, 0, 0, 28, 0, 0, 0, 0, 25, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v9 : PLift (checkEntries (2^225) r9 = true) :=
  ⟨by decide +kernel⟩

def r10 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 58, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v10 : PLift (checkEntries (2^250) r10 = true) :=
  ⟨by decide +kernel⟩

def r11 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 83, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 67, 0, 0, 0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v11 : PLift (checkEntries (2^275) r11 = true) :=
  ⟨by decide +kernel⟩

def r12 : List ℕ := [0, 0, 0, 0, 76, 0, 0, 0, 0, 0, 0, 26, 0, 0, 0, 0, 0, 28, 0, 0, 0, 0, 0, 30, 0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v12 : PLift (checkEntries (2^300) r12 = true) :=
  ⟨by decide +kernel⟩

def r13 : List ℕ := [0, 46, 0, 0, 0, 0, 0, 57, 0, 0, 0, 0, 0, 0, 0, 0, 0, 70, 0, 0, 30, 0, 0, 0, 0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v13 : PLift (checkEntries (2^325) r13 = true) :=
  ⟨by decide +kernel⟩

def r14 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 47, 0, 0, 0, 0, 0, 0, 23, 0, 0, 0, 36]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v14 : PLift (checkEntries (2^350) r14 = true) :=
  ⟨by decide +kernel⟩

def r15 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 55, 0, 0, 0, 0, 0, 0, 0, 0, 0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v15 : PLift (checkEntries (2^375) r15 = true) :=
  ⟨by decide +kernel⟩

def r16 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 78, 0, 0, 0, 0, 0, 0, 26]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v16 : PLift (checkEntries (2^400) r16 = true) :=
  ⟨by decide +kernel⟩

def r17 : List ℕ := [0, 88, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 63, 0, 0, 0, 0, 0, 0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v17 : PLift (checkEntries (2^425) r17 = true) :=
  ⟨by decide +kernel⟩

def r18 : List ℕ := [0, 0, 0, 0, 0, 34, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 84, 0, 0, 109, 0, 0, 139]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v18 : PLift (checkEntries (2^450) r18 = true) :=
  ⟨by decide +kernel⟩

def r19 : List ℕ := [12, 0, 0, 0, 0, 0, 0, 0, 121, 0, 0, 0, 0, 0, 123, 40, 0, 0, 0, 0, 0, 0, 0, 0, 0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v19 : PLift (checkEntries (2^475) r19 = true) :=
  ⟨by decide +kernel⟩

def r20 : List ℕ := [0, 0, 0, 0, 0, 15, 0, 0, 0, 0, 0, 0, 99, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 117, 141]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v20 : PLift (checkEntries (2^500) r20 = true) :=
  ⟨by decide +kernel⟩

def r21 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 101, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v21 : PLift (checkEntries (2^525) r21 = true) :=
  ⟨by decide +kernel⟩

def r22 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 145, 0, 0, 0, 0, 0, 0, 0, 56, 0, 0, 0, 0, 0, 0, 0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v22 : PLift (checkEntries (2^550) r22 = true) :=
  ⟨by decide +kernel⟩

def r23 : List ℕ := [0, 0, 0, 0, 0, 0, 79, 0, 0, 166, 68, 0, 0, 114, 0, 0, 0, 0, 50, 0, 0, 0, 0, 0, 0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v23 : PLift (checkEntries (2^575) r23 = true) :=
  ⟨by decide +kernel⟩

def r24 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 80, 26, 0, 110, 0, 0, 0, 0, 0, 0, 182, 0, 51, 0, 0, 0, 0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v24 : PLift (checkEntries (2^600) r24 = true) :=
  ⟨by decide +kernel⟩

def r25 : List ℕ := [0, 59, 0, 0, 0, 0, 0, 66, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 42, 0, 140, 0, 0, 0, 44]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v25 : PLift (checkEntries (2^625) r25 = true) :=
  ⟨by decide +kernel⟩

def r26 : List ℕ := [125, 175, 0, 171, 0, 0, 0, 0, 0, 0, 144, 0, 0, 65, 0, 0, 0, 0, 0, 140, 49, 0, 0, 0, 0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v26 : PLift (checkEntries (2^650) r26 = true) :=
  ⟨by decide +kernel⟩

def r27 : List ℕ := [0, 0, 0, 130, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 99, 0, 0, 135, 154, 96, 101, 23, 0, 0, 0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v27 : PLift (checkEntries (2^675) r27 = true) :=
  ⟨by decide +kernel⟩

def r28 : List ℕ := [0, 0, 87, 0, 8, 0, 150, 0, 0, 0, 10, 0, 0, 0, 0, 109, 0, 36, 73, 0, 0, 146, 125, 0, 0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v28 : PLift (checkEntries (2^700) r28 = true) :=
  ⟨by decide +kernel⟩

def r29 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 21, 0, 0, 101, 0, 0, 0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v29 : PLift (checkEntries (2^725) r29 = true) :=
  ⟨by decide +kernel⟩

def r30 : List ℕ := [0, 0, 0, 0, 0, 0, 182, 0, 0, 52, 0, 0, 0, 190, 0, 0, 0, 0, 0, 0, 91, 0, 0, 0, 0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v30 : PLift (checkEntries (2^750) r30 = true) :=
  ⟨by decide +kernel⟩

def r31 : List ℕ := [118, 0, 161, 0, 0, 0, 56, 103, 0, 0, 0, 0, 82, 0, 0, 0, 55, 0, 0, 0, 0, 0, 0, 0, 145]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v31 : PLift (checkEntries (2^775) r31 = true) :=
  ⟨by decide +kernel⟩

def r32 : List ℕ := [0, 118, 0, 0, 0, 0, 0, 75, 0, 0, 0, 0, 0, 0, 0, 0, 12, 0, 175, 223, 0, 0, 0, 0, 111]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v32 : PLift (checkEntries (2^800) r32 = true) :=
  ⟨by decide +kernel⟩

def r33 : List ℕ := [0, 0, 0, 109, 0, 183, 0, 0, 0, 0, 0, 0, 33, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v33 : PLift (checkEntries (2^825) r33 = true) :=
  ⟨by decide +kernel⟩

def r34 : List ℕ := [0, 17, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 189, 0, 0, 0, 147, 0, 0, 0, 0, 0, 0, 0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v34 : PLift (checkEntries (2^850) r34 = true) :=
  ⟨by decide +kernel⟩

def r35 : List ℕ := [0, 0, 0, 0, 0, 108, 0, 0, 169, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v35 : PLift (checkEntries (2^875) r35 = true) :=
  ⟨by decide +kernel⟩

def r36 : List ℕ := [0, 0, 107, 0, 0, 0, 49, 0, 0, 53, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 191, 0, 0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v36 : PLift (checkEntries (2^900) r36 = true) :=
  ⟨by decide +kernel⟩

def r37 : List ℕ := [230, 0, 185, 0, 0, 147, 224, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 272, 0, 0, 0, 0, 0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v37 : PLift (checkEntries (2^925) r37 = true) :=
  ⟨by decide +kernel⟩

def r38 : List ℕ := [0, 0, 0, 0, 147, 0, 0, 0, 252, 0, 0, 0, 0, 0, 0, 0, 0, 245, 0, 123, 0, 0, 58, 107, 280]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v38 : PLift (checkEntries (2^950) r38 = true) :=
  ⟨by decide +kernel⟩

def r39 : List ℕ := [22, 0, 0, 60, 0, 0, 171, 0, 0, 49, 238, 0, 108, 0, 0, 0, 25, 67, 0, 0, 0, 0, 35, 0, 0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v39 : PLift (checkEntries (2^975) r39 = true) :=
  ⟨by decide +kernel⟩

def r40 : List ℕ := [137, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 301, 13, 115, 0, 0, 0, 0, 0, 127, 0, 0, 150]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v40 : PLift (checkEntries (2^1000) r40 = true) :=
  ⟨by decide +kernel⟩

def r41 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 304, 0, 110, 0, 233, 0, 2, 163, 140, 0, 0, 0, 158, 0, 0, 0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v41 : PLift (checkEntries (2^1025) r41 = true) :=
  ⟨by decide +kernel⟩

def r42 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 52, 149, 230, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v42 : PLift (checkEntries (2^1050) r42 = true) :=
  ⟨by decide +kernel⟩

def r43 : List ℕ := [0, 0, 0, 0, 257, 0, 183, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 64, 22, 0, 249, 0, 124, 0, 188]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v43 : PLift (checkEntries (2^1075) r43 = true) :=
  ⟨by decide +kernel⟩

def r44 : List ℕ := [0, 0, 0, 0, 229, 0, 0, 171, 317, 0, 0, 0, 0, 0, 0, 0, 0, 0, 202, 166, 55, 0, 143, 172, 0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v44 : PLift (checkEntries (2^1100) r44 = true) :=
  ⟨by decide +kernel⟩

def r45 : List ℕ := [0, 305, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 101, 0, 0, 262, 0, 0, 174]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v45 : PLift (checkEntries (2^1125) r45 = true) :=
  ⟨by decide +kernel⟩

def r46 : List ℕ := [0, 0, 128, 0, 0, 0, 0, 0, 0, 282, 0, 218, 0, 0, 0, 0, 0, 13, 0, 112, 0, 0, 0, 0, 147]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v46 : PLift (checkEntries (2^1150) r46 = true) :=
  ⟨by decide +kernel⟩

def r47 : List ℕ := [0, 297, 0, 0, 164, 0, 0, 0, 0, 0, 0, 0, 0, 0, 95, 0, 147, 0, 0, 0, 0, 0, 0, 12, 0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v47 : PLift (checkEntries (2^1175) r47 = true) :=
  ⟨by decide +kernel⟩

def r48 : List ℕ := [0, 0, 0, 197, 0, 0, 0, 0, 240, 199, 117, 86, 0, 0, 0, 0, 0, 0, 0, 115, 0, 0, 0, 0, 0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v48 : PLift (checkEntries (2^1200) r48 = true) :=
  ⟨by decide +kernel⟩

def r49 : List ℕ := [95, 162, 0, 0, 123, 0, 0, 0, 0, 0, 65, 0, 0, 0, 0, 58, 0, 240, 115, 0, 0, 323, 0, 0, 315]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v49 : PLift (checkEntries (2^1225) r49 = true) :=
  ⟨by decide +kernel⟩

def r50 : List ℕ := [0, 0, 0, 126, 37, 0, 0, 0, 0, 373, 0, 0, 0, 236, 0, 0, 0, 0, 0, 73, 0, 14, 0, 0, 0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v50 : PLift (checkEntries (2^1250) r50 = true) :=
  ⟨by decide +kernel⟩

def r51 : List ℕ := [0, 71, 0, 0, 0, 128, 0, 73, 0, 0, 0, 0, 0, 196, 0, 0, 0, 0, 3, 0, 289, 0, 218, 0, 0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v51 : PLift (checkEntries (2^1275) r51 = true) :=
  ⟨by decide +kernel⟩

def r52 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 35, 0, 0, 0, 0, 0, 0, 0, 0, 0, 371, 0, 0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v52 : PLift (checkEntries (2^1300) r52 = true) :=
  ⟨by decide +kernel⟩

def r53 : List ℕ := [0, 0, 0, 0, 0, 145, 75, 0, 0, 0, 0, 0, 0, 0, 0, 0, 386, 215, 0, 0, 354, 0, 195, 0, 326]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v53 : PLift (checkEntries (2^1325) r53 = true) :=
  ⟨by decide +kernel⟩

def r54 : List ℕ := [97, 0, 0, 0, 0, 0, 118, 0, 0, 0, 232, 6, 0, 0, 46, 0, 0, 0, 0, 114, 43, 0, 77, 30, 0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v54 : PLift (checkEntries (2^1350) r54 = true) :=
  ⟨by decide +kernel⟩

def r55 : List ℕ := [0, 0, 0, 79, 9, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 360, 0, 0, 0, 0, 0, 0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v55 : PLift (checkEntries (2^1375) r55 = true) :=
  ⟨by decide +kernel⟩

def r56 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 234, 140, 0, 269, 100, 0, 0, 77, 0, 12, 368, 0, 412]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v56 : PLift (checkEntries (2^1400) r56 = true) :=
  ⟨by decide +kernel⟩

def r57 : List ℕ := [0, 0, 28, 270, 0, 239, 0, 254, 0, 0, 0, 0, 0, 39, 0, 0, 0, 166, 0, 354, 0, 0, 153, 0, 0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v57 : PLift (checkEntries (2^1425) r57 = true) :=
  ⟨by decide +kernel⟩

def r58 : List ℕ := [0, 0, 0, 0, 0, 189, 0, 0, 169, 0, 157, 344, 0, 162, 0, 0, 0, 0, 0, 163, 0, 334, 0, 20, 0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v58 : PLift (checkEntries (2^1450) r58 = true) :=
  ⟨by decide +kernel⟩

def r59 : List ℕ := [0, 0, 0, 0, 0, 0, 38, 41, 0, 0, 0, 243, 0, 0, 0, 0, 154, 0, 141, 0, 360, 0, 0, 0, 42]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v59 : PLift (checkEntries (2^1475) r59 = true) :=
  ⟨by decide +kernel⟩

def r60 : List ℕ := [0, 0, 0, 0, 0, 331, 440, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 372, 0, 53, 0, 25, 0, 0, 0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v60 : PLift (checkEntries (2^1500) r60 = true) :=
  ⟨by decide +kernel⟩

def r61 : List ℕ := [0, 0, 132, 0, 0, 0, 348, 26, 0, 232, 0, 0, 0, 140, 0, 2, 138, 0, 0, 0, 0, 0, 0, 0, 0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v61 : PLift (checkEntries (2^1525) r61 = true) :=
  ⟨by decide +kernel⟩

def r62 : List ℕ := [413, 0, 346, 331, 425, 300, 187, 0, 0, 0, 0, 0, 155, 0, 0, 0, 0, 0, 157, 0, 0, 0, 222, 0, 0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v62 : PLift (checkEntries (2^1550) r62 = true) :=
  ⟨by decide +kernel⟩

def r63 : List ℕ := [0, 0, 343, 0, 0, 273, 353, 0, 0, 0, 0, 0, 0, 106, 115, 0, 0, 230, 0, 0, 0, 465, 0, 0, 0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v63 : PLift (checkEntries (2^1575) r63 = true) :=
  ⟨by decide +kernel⟩

def r64 : List ℕ := [191, 240, 0, 0, 0, 0, 32, 0, 36, 41, 0, 0, 0, 218, 396, 0, 0, 481, 0, 0, 20, 0, 119, 483, 369]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v64 : PLift (checkEntries (2^1600) r64 = true) :=
  ⟨by decide +kernel⟩

def r65 : List ℕ := [0, 0, 0, 83, 73, 0, 65, 77, 0, 0, 0, 0, 66, 0, 0, 187, 491, 488, 178, 0, 92, 345, 162, 0, 0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v65 : PLift (checkEntries (2^1625) r65 = true) :=
  ⟨by decide +kernel⟩

def r66 : List ℕ := [0, 0, 62, 0, 0, 0, 0, 0, 412, 334, 0, 0, 305, 0, 26, 0, 0, 0, 0, 348, 167, 0, 0, 0, 185]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v66 : PLift (checkEntries (2^1650) r66 = true) :=
  ⟨by decide +kernel⟩

def r67 : List ℕ := [0, 0, 231, 74, 0, 0, 0, 378, 0, 0, 373, 289, 0, 92, 397, 427, 170, 0, 0, 0, 87, 0, 0, 101, 265]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v67 : PLift (checkEntries (2^1675) r67 = true) :=
  ⟨by decide +kernel⟩

def r68 : List ℕ := [0, 0, 0, 428, 393, 242, 0, 60, 0, 0, 357, 0, 0, 18, 33, 0, 0, 115, 0, 0, 0, 0, 0, 346, 0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v68 : PLift (checkEntries (2^1700) r68 = true) :=
  ⟨by decide +kernel⟩

def r69 : List ℕ := [433, 0, 377, 0, 0, 0, 0, 415, 0, 109, 0, 0, 0, 0, 108, 0, 0, 0, 29, 0, 0, 0, 0, 0, 0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v69 : PLift (checkEntries (2^1725) r69 = true) :=
  ⟨by decide +kernel⟩

def r70 : List ℕ := [0, 0, 240, 0, 508, 0, 0, 38, 0, 0, 510, 0, 330, 232, 504, 402, 0, 0, 152, 0, 32, 0, 0, 250, 0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v70 : PLift (checkEntries (2^1750) r70 = true) :=
  ⟨by decide +kernel⟩

def r71 : List ℕ := [0, 276, 0, 0, 0, 189, 0, 184, 0, 253, 0, 0, 0, 49, 0, 532, 0, 290, 0, 0, 399, 0, 0, 0, 0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v71 : PLift (checkEntries (2^1775) r71 = true) :=
  ⟨by decide +kernel⟩

def r72 : List ℕ := [0, 0, 29, 0, 0, 57, 0, 305, 253, 93, 0, 0, 0, 0, 0, 12, 0, 0, 0, 432, 0, 0, 385, 405, 0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v72 : PLift (checkEntries (2^1800) r72 = true) :=
  ⟨by decide +kernel⟩

def r73 : List ℕ := [0, 47, 0, 0, 0, 275, 0, 413, 0, 0, 30, 0, 86, 280, 311, 0, 0, 436, 489, 0, 313, 274, 0, 153, 0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v73 : PLift (checkEntries (2^1825) r73 = true) :=
  ⟨by decide +kernel⟩

def r74 : List ℕ := [442, 34, 113, 0, 482, 175, 427, 0, 0, 187, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 532, 477, 74, 0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v74 : PLift (checkEntries (2^1850) r74 = true) :=
  ⟨by decide +kernel⟩

def r75 : List ℕ := [0, 376, 0, 326, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 490, 294, 0, 0, 0, 0, 462, 0, 0, 0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v75 : PLift (checkEntries (2^1875) r75 = true) :=
  ⟨by decide +kernel⟩

def r76 : List ℕ := [0, 0, 0, 76, 417, 0, 0, 0, 86, 235, 4, 261, 0, 0, 474, 0, 6, 0, 278, 0, 404, 0, 0, 0, 0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v76 : PLift (checkEntries (2^1900) r76 = true) :=
  ⟨by decide +kernel⟩

def r77 : List ℕ := [0, 0, 38, 0, 0, 0, 375, 0, 0, 0, 537, 0, 0, 0, 0, 203, 0, 0, 0, 0, 0, 0, 558, 77, 0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v77 : PLift (checkEntries (2^1925) r77 = true) :=
  ⟨by decide +kernel⟩

def r78 : List ℕ := [486, 0, 0, 387, 0, 0, 0, 0, 0, 182, 0, 424, 0, 0, 0, 0, 95, 67, 389, 0, 21, 0, 208, 93, 0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v78 : PLift (checkEntries (2^1950) r78 = true) :=
  ⟨by decide +kernel⟩

def r79 : List ℕ := [465, 555, 0, 0, 0, 248, 467, 0, 462, 272, 0, 13, 162, 73, 0, 0, 0, 477, 98, 0, 0, 0, 180, 0, 0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v79 : PLift (checkEntries (2^1975) r79 = true) :=
  ⟨by decide +kernel⟩

def r80 : List ℕ := [0, 0, 72, 0, 177, 469, 0, 0, 0, 97, 0, 553, 0, 0, 0, 0, 21, 525, 0, 0, 0, 0, 272, 347, 0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v80 : PLift (checkEntries (2^2000) r80 = true) :=
  ⟨by decide +kernel⟩

def r81 : List ℕ := [180, 0, 3, 0, 0, 0, 0, 558, 0, 406, 19, 307, 419, 0, 358, 2, 129, 164, 0, 0, 0, 141, 19, 0, 543]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v81 : PLift (checkEntries (2^2025) r81 = true) :=
  ⟨by decide +kernel⟩

def r82 : List ℕ := [0, 0, 14, 0, 0, 417, 0, 0, 74, 0, 0, 385, 0, 0, 309, 297, 495, 64, 0, 620, 0, 0, 343, 443, 0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v82 : PLift (checkEntries (2^2050) r82 = true) :=
  ⟨by decide +kernel⟩

def r83 : List ℕ := [19, 0, 592, 207, 0, 0, 347, 0, 0, 50, 199, 0, 607, 472, 0, 0, 0, 0, 0, 122, 387, 0, 0, 0, 25]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v83 : PLift (checkEntries (2^2075) r83 = true) :=
  ⟨by decide +kernel⟩

def r84 : List ℕ := [123, 0, 65, 161, 0, 0, 142, 0, 0, 269, 0, 199, 143, 449, 497, 468, 343, 0, 0, 0, 323, 0, 0, 0, 427]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v84 : PLift (checkEntries (2^2100) r84 = true) :=
  ⟨by decide +kernel⟩

def r85 : List ℕ := [0, 0, 359, 205, 194, 0, 0, 248, 0, 74, 0, 191, 496, 499, 0, 106, 0, 0, 0, 0, 55, 0, 0, 214, 0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v85 : PLift (checkEntries (2^2125) r85 = true) :=
  ⟨by decide +kernel⟩

def r86 : List ℕ := [173, 282, 449, 189, 0, 79, 175, 0, 0, 0, 0, 81, 0, 0, 0, 0, 0, 237, 192, 0, 0, 185, 0, 0, 339]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v86 : PLift (checkEntries (2^2150) r86 = true) :=
  ⟨by decide +kernel⟩

def r87 : List ℕ := [66, 15, 373, 0, 25, 0, 422, 0, 0, 417, 82, 150, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 609, 0, 388]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v87 : PLift (checkEntries (2^2175) r87 = true) :=
  ⟨by decide +kernel⟩

def r88 : List ℕ := [0, 0, 0, 5, 45, 0, 202, 0, 0, 0, 0, 0, 625, 73, 133, 117, 200, 520, 489, 115, 0, 355, 287, 0, 0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v88 : PLift (checkEntries (2^2200) r88 = true) :=
  ⟨by decide +kernel⟩

def r89 : List ℕ := [0, 0, 0, 0, 316, 0, 0, 0, 0, 0, 125, 377, 0, 432, 410, 0, 0, 0, 581, 141, 405, 292, 0, 0, 256]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v89 : PLift (checkEntries (2^2225) r89 = true) :=
  ⟨by decide +kernel⟩

def r90 : List ℕ := [0, 407, 0, 0, 136, 0, 0, 0, 236, 345, 0, 213, 234, 590, 0, 179, 0, 0, 0, 0, 189, 0, 96, 394, 403]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v90 : PLift (checkEntries (2^2250) r90 = true) :=
  ⟨by decide +kernel⟩

def r91 : List ℕ := [0, 0, 459, 0, 0, 0, 0, 52, 0, 0, 301, 0, 0, 75, 113, 597, 513, 0, 522, 578, 0, 450, 359, 128, 0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v91 : PLift (checkEntries (2^2275) r91 = true) :=
  ⟨by decide +kernel⟩

def r92 : List ℕ := [0, 0, 0, 0, 0, 289, 0, 0, 0, 239, 190, 0, 8, 41, 0, 241, 0, 399, 0, 54, 74, 243, 176, 329, 132]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v92 : PLift (checkEntries (2^2300) r92 = true) :=
  ⟨by decide +kernel⟩

def r93 : List ℕ := [0, 299, 0, 310, 403, 0, 0, 105, 454, 0, 0, 659, 416, 0, 537, 48, 399, 0, 0, 0, 474, 541, 445, 0, 0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v93 : PLift (checkEntries (2^2325) r93 = true) :=
  ⟨by decide +kernel⟩

def r94 : List ℕ := [0, 510, 0, 436, 125, 0, 0, 512, 0, 473, 340, 57, 37, 513, 0, 0, 0, 22, 234, 6, 0, 0, 0, 0, 60]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v94 : PLift (checkEntries (2^2350) r94 = true) :=
  ⟨by decide +kernel⟩

def r95 : List ℕ := [0, 290, 0, 0, 0, 516, 142, 0, 234, 0, 0, 342, 144, 152, 465, 711, 352, 509, 608, 56, 475, 0, 0, 0, 502]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v95 : PLift (checkEntries (2^2375) r95 = true) :=
  ⟨by decide +kernel⟩

def r96 : List ℕ := [186, 477, 52, 0, 0, 0, 34, 247, 83, 433, 0, 0, 112, 0, 41, 463, 0, 630, 726, 0, 0, 339, 0, 306, 714]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v96 : PLift (checkEntries (2^2400) r96 = true) :=
  ⟨by decide +kernel⟩

def r97 : List ℕ := [547, 74, 0, 424, 308, 0, 85, 635, 0, 190, 0, 432, 87, 63, 0, 0, 250, 442, 0, 0, 0, 0, 0, 725, 0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v97 : PLift (checkEntries (2^2425) r97 = true) :=
  ⟨by decide +kernel⟩

def r98 : List ℕ := [0, 0, 93, 0, 183, 0, 269, 0, 679, 408, 10, 605, 0, 221, 0, 486, 0, 502, 0, 243, 583, 132, 0, 0, 0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v98 : PLift (checkEntries (2^2450) r98 = true) :=
  ⟨by decide +kernel⟩

def r99 : List ℕ := [195, 623, 0, 0, 0, 0, 420, 140, 0, 280, 287, 0, 0, 0, 742, 720, 133, 609, 0, 0, 602, 588, 127, 0, 0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v99 : PLift (checkEntries (2^2475) r99 = true) :=
  ⟨by decide +kernel⟩

def r100 : List ℕ := [529, 357, 0, 0, 351, 541, 0, 0, 666, 0, 0, 96, 217, 0, 459, 0, 671, 0, 0, 641, 491, 436, 0, 0, 446]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v100 : PLift (checkEntries (2^2500) r100 = true) :=
  ⟨by decide +kernel⟩

def r101 : List ℕ := [115, 180, 69, 539, 0, 0, 515, 0, 0, 0, 0, 0, 0, 697, 715, 2, 622, 0, 0, 100, 0, 4, 0, 640, 0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v101 : PLift (checkEntries (2^2525) r101 = true) :=
  ⟨by decide +kernel⟩

def r102 : List ℕ := [0, 0, 5, 581, 394, 485, 391, 343, 0, 374, 0, 242, 166, 0, 0, 0, 109, 0, 0, 0, 484, 331, 103, 0, 0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v102 : PLift (checkEntries (2^2550) r102 = true) :=
  ⟨by decide +kernel⟩

def r103 : List ℕ := [340, 597, 0, 105, 0, 18, 517, 0, 738, 335, 0, 88, 123, 737, 0, 0, 0, 348, 0, 0, 473, 0, 62, 0, 192]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v103 : PLift (checkEntries (2^2575) r103 = true) :=
  ⟨by decide +kernel⟩

def r104 : List ℕ := [0, 581, 0, 0, 487, 25, 762, 0, 142, 724, 414, 668, 0, 0, 380, 112, 398, 0, 622, 395, 0, 0, 518, 160, 229]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v104 : PLift (checkEntries (2^2600) r104 = true) :=
  ⟨by decide +kernel⟩

def r105 : List ℕ := [179, 0, 448, 675, 0, 509, 0, 113, 467, 0, 0, 154, 532, 179, 0, 0, 56, 564, 0, 16, 0, 55, 0, 34, 240]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v105 : PLift (checkEntries (2^2625) r105 = true) :=
  ⟨by decide +kernel⟩

def r106 : List ℕ := [17, 430, 0, 0, 468, 0, 0, 0, 189, 0, 585, 702, 187, 0, 296, 332, 0, 0, 435, 0, 757, 25, 618, 0, 21]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v106 : PLift (checkEntries (2^2650) r106 = true) :=
  ⟨by decide +kernel⟩

def r107 : List ℕ := [259, 0, 0, 0, 0, 0, 0, 0, 165, 0, 0, 0, 0, 0, 0, 805, 217, 0, 200, 602, 718, 252, 0, 489, 0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v107 : PLift (checkEntries (2^2675) r107 = true) :=
  ⟨by decide +kernel⟩

def r108 : List ℕ := [0, 234, 89, 507, 288, 620, 479, 255, 327, 413, 188, 284, 30, 0, 526, 0, 714, 0, 0, 238, 0, 594, 0, 0, 0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v108 : PLift (checkEntries (2^2700) r108 = true) :=
  ⟨by decide +kernel⟩

def r109 : List ℕ := [737, 0, 0, 381, 735, 677, 267, 704, 271, 0, 0, 0, 394, 0, 0, 0, 0, 0, 0, 0, 630, 709, 0, 390, 0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v109 : PLift (checkEntries (2^2725) r109 = true) :=
  ⟨by decide +kernel⟩

def r110 : List ℕ := [0, 0, 483, 371, 0, 365, 0, 0, 209, 0, 364, 0, 0, 757, 0, 0, 0, 446, 10, 0, 0, 288, 478, 448, 178]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v110 : PLift (checkEntries (2^2750) r110 = true) :=
  ⟨by decide +kernel⟩

def r111 : List ℕ := [36, 99, 0, 480, 0, 0, 794, 661, 0, 378, 636, 621, 0, 0, 0, 320, 0, 0, 356, 0, 0, 0, 610, 827, 792]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v111 : PLift (checkEntries (2^2775) r111 = true) :=
  ⟨by decide +kernel⟩

def r112 : List ℕ := [0, 240, 314, 0, 828, 456, 113, 0, 79, 63, 0, 59, 111, 692, 287, 152, 478, 61, 77, 89, 0, 474, 0, 37, 78]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v112 : PLift (checkEntries (2^2800) r112 = true) :=
  ⟨by decide +kernel⟩

def r113 : List ℕ := [32, 0, 0, 831, 551, 43, 34, 0, 0, 126, 0, 0, 35, 527, 601, 0, 0, 0, 546, 684, 0, 98, 0, 0, 284]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v113 : PLift (checkEntries (2^2825) r113 = true) :=
  ⟨by decide +kernel⟩

def r114 : List ℕ := [0, 0, 0, 226, 330, 0, 0, 0, 0, 314, 0, 0, 33, 0, 17, 0, 0, 472, 0, 0, 44, 765, 434, 0, 85]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v114 : PLift (checkEntries (2^2850) r114 = true) :=
  ⟨by decide +kernel⟩

def r115 : List ℕ := [817, 169, 354, 109, 19, 87, 0, 672, 657, 667, 518, 648, 0, 0, 0, 0, 0, 449, 0, 0, 708, 166, 247, 0, 174]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v115 : PLift (checkEntries (2^2875) r115 = true) :=
  ⟨by decide +kernel⟩

def r116 : List ℕ := [0, 0, 0, 170, 0, 0, 758, 17, 0, 172, 0, 0, 645, 0, 0, 0, 503, 523, 93, 307, 113, 737, 0, 482, 46]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v116 : PLift (checkEntries (2^2900) r116 = true) :=
  ⟨by decide +kernel⟩

def r117 : List ℕ := [283, 312, 420, 808, 484, 443, 126, 181, 0, 106, 394, 0, 538, 183, 200, 697, 455, 477, 0, 244, 447, 0, 0, 303, 0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v117 : PLift (checkEntries (2^2925) r117 = true) :=
  ⟨by decide +kernel⟩

def r118 : List ℕ := [671, 139, 880, 0, 549, 772, 296, 0, 0, 0, 0, 887, 637, 682, 0, 35, 0, 320, 489, 366, 417, 0, 33, 0, 499]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v118 : PLift (checkEntries (2^2950) r118 = true) :=
  ⟨by decide +kernel⟩

def r119 : List ℕ := [0, 0, 0, 503, 810, 95, 0, 168, 211, 637, 0, 0, 204, 754, 845, 0, 0, 0, 62, 568, 467, 0, 347, 0, 0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v119 : PLift (checkEntries (2^2975) r119 = true) :=
  ⟨by decide +kernel⟩

def r120 : List ℕ := [0, 0, 0, 0, 189, 511, 0, 0, 18, 0, 202, 0, 59, 0, 481, 571, 0, 516, 0, 0, 0, 0, 514, 663, 0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v120 : PLift (checkEntries (2^3000) r120 = true) :=
  ⟨by decide +kernel⟩

def r121 : List ℕ := [6, 9, 0, 0, 713, 787, 404, 0, 361, 309, 178, 0, 0, 0, 363, 2, 190, 466, 185, 0, 0, 0, 192, 614, 538]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v121 : PLift (checkEntries (2^3025) r121 = true) :=
  ⟨by decide +kernel⟩

def r122 : List ℕ := [0, 182, 72, 0, 510, 384, 0, 883, 0, 503, 136, 0, 0, 0, 0, 29, 0, 496, 162, 0, 0, 274, 0, 224, 35]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v122 : PLift (checkEntries (2^3050) r122 = true) :=
  ⟨by decide +kernel⟩

def r123 : List ℕ := [0, 674, 706, 0, 268, 0, 891, 672, 738, 0, 875, 151, 774, 797, 212, 0, 728, 424, 0, 773, 585, 878, 192, 856, 0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v123 : PLift (checkEntries (2^3075) r123 = true) :=
  ⟨by decide +kernel⟩

def r124 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 16, 451, 422, 0, 568, 0, 580, 312, 645, 0, 0, 187, 0, 314, 226, 0, 0, 732]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v124 : PLift (checkEntries (2^3100) r124 = true) :=
  ⟨by decide +kernel⟩

def r125 : List ℕ := [43, 54, 0, 751, 326, 0, 182, 0, 559, 0, 0, 235, 0, 662, 0, 0, 399, 0, 0, 694, 0, 141, 0, 624, 0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v125 : PLift (checkEntries (2^3125) r125 = true) :=
  ⟨by decide +kernel⟩

def r126 : List ℕ := [0, 344, 702, 210, 0, 0, 836, 368, 51, 0, 672, 0, 140, 0, 159, 0, 0, 0, 268, 0, 781, 300, 0, 368, 634]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v126 : PLift (checkEntries (2^3150) r126 = true) :=
  ⟨by decide +kernel⟩

def r127 : List ℕ := [0, 0, 0, 338, 369, 342, 0, 52, 0, 0, 0, 0, 0, 0, 115, 63, 572, 861, 100, 0, 0, 0, 797, 0, 123]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v127 : PLift (checkEntries (2^3175) r127 = true) :=
  ⟨by decide +kernel⟩

def r128 : List ℕ := [85, 22, 351, 0, 822, 0, 0, 0, 0, 198, 0, 68, 0, 459, 0, 786, 0, 479, 619, 112, 0, 387, 391, 0, 469]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v128 : PLift (checkEntries (2^3200) r128 = true) :=
  ⟨by decide +kernel⟩

def r129 : List ℕ := [47, 538, 660, 0, 0, 702, 0, 627, 0, 733, 338, 653, 223, 518, 116, 624, 683, 729, 127, 519, 379, 506, 0, 0, 484]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v129 : PLift (checkEntries (2^3225) r129 = true) :=
  ⟨by decide +kernel⟩

def r130 : List ℕ := [401, 298, 288, 0, 964, 0, 936, 55, 0, 809, 0, 100, 0, 822, 28, 138, 0, 384, 729, 98, 0, 0, 268, 0, 0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v130 : PLift (checkEntries (2^3250) r130 = true) :=
  ⟨by decide +kernel⟩

def r131 : List ℕ := [0, 0, 0, 549, 566, 0, 0, 534, 55, 636, 715, 662, 110, 0, 0, 0, 890, 0, 112, 304, 951, 0, 346, 578, 598]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v131 : PLift (checkEntries (2^3275) r131 = true) :=
  ⟨by decide +kernel⟩

def r132 : List ℕ := [473, 378, 120, 0, 580, 0, 0, 643, 519, 0, 0, 0, 817, 0, 500, 7, 313, 156, 967, 366, 0, 148, 551, 317, 695]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v132 : PLift (checkEntries (2^3300) r132 = true) :=
  ⟨by decide +kernel⟩

def r133 : List ℕ := [612, 0, 0, 187, 382, 316, 0, 0, 0, 0, 0, 160, 553, 638, 529, 321, 0, 0, 734, 392, 484, 653, 643, 154, 0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v133 : PLift (checkEntries (2^3325) r133 = true) :=
  ⟨by decide +kernel⟩

def r134 : List ℕ := [394, 745, 467, 322, 287, 491, 434, 480, 410, 0, 0, 422, 151, 537, 0, 0, 264, 409, 153, 539, 324, 0, 246, 0, 0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v134 : PLift (checkEntries (2^3350) r134 = true) :=
  ⟨by decide +kernel⟩

def r135 : List ℕ := [0, 223, 0, 0, 434, 0, 45, 0, 196, 282, 697, 564, 677, 0, 0, 0, 243, 232, 0, 651, 0, 214, 100, 7, 0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v135 : PLift (checkEntries (2^3375) r135 = true) :=
  ⟨by decide +kernel⟩

def r136 : List ℕ := [1004, 0, 46, 760, 236, 654, 0, 697, 0, 705, 793, 0, 534, 12, 149, 304, 743, 0, 0, 519, 591, 232, 638, 0, 0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v136 : PLift (checkEntries (2^3400) r136 = true) :=
  ⟨by decide +kernel⟩

def r137 : List ℕ := [262, 740, 109, 0, 0, 0, 625, 0, 776, 184, 0, 511, 588, 327, 38, 0, 554, 0, 997, 76, 280, 0, 812, 0, 718]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v137 : PLift (checkEntries (2^3425) r137 = true) :=
  ⟨by decide +kernel⟩

def r138 : List ℕ := [0, 0, 809, 0, 729, 892, 800, 165, 915, 0, 389, 0, 0, 211, 254, 0, 74, 0, 0, 147, 0, 173, 0, 625, 0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v138 : PLift (checkEntries (2^3450) r138 = true) :=
  ⟨by decide +kernel⟩

def r139 : List ℕ := [784, 0, 0, 499, 99, 522, 846, 544, 0, 0, 1014, 0, 202, 658, 0, 449, 831, 0, 0, 0, 858, 291, 0, 0, 370]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v139 : PLift (checkEntries (2^3475) r139 = true) :=
  ⟨by decide +kernel⟩

def r140 : List ℕ := [168, 0, 0, 206, 0, 724, 520, 129, 323, 827, 330, 0, 765, 0, 8, 0, 666, 697, 368, 453, 0, 904, 0, 262, 822]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v140 : PLift (checkEntries (2^3500) r140 = true) :=
  ⟨by decide +kernel⟩

def r141 : List ℕ := [0, 941, 0, 0, 0, 0, 0, 141, 234, 298, 0, 864, 0, 0, 469, 2, 0, 0, 269, 0, 169, 0, 0, 0, 531]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v141 : PLift (checkEntries (2^3525) r141 = true) :=
  ⟨by decide +kernel⟩

def r142 : List ℕ := [0, 181, 48, 457, 1031, 0, 127, 0, 0, 690, 0, 0, 303, 0, 0, 707, 153, 40, 0, 0, 0, 575, 0, 67, 0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v142 : PLift (checkEntries (2^3550) r142 = true) :=
  ⟨by decide +kernel⟩

def r143 : List ℕ := [47, 626, 51, 411, 189, 377, 0, 164, 357, 0, 124, 0, 827, 748, 0, 542, 54, 921, 690, 70, 100, 0, 147, 1062, 0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v143 : PLift (checkEntries (2^3575) r143 = true) :=
  ⟨by decide +kernel⟩

def r144 : List ℕ := [71, 452, 0, 41, 0, 0, 431, 329, 284, 0, 417, 855, 0, 0, 586, 261, 780, 0, 988, 0, 279, 133, 810, 0, 0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v144 : PLift (checkEntries (2^3600) r144 = true) :=
  ⟨by decide +kernel⟩

def r145 : List ℕ := [0, 619, 0, 474, 0, 949, 246, 531, 509, 668, 0, 887, 0, 611, 0, 0, 0, 663, 0, 461, 0, 1063, 401, 20, 425]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v145 : PLift (checkEntries (2^3625) r145 = true) :=
  ⟨by decide +kernel⟩

def r146 : List ℕ := [758, 503, 76, 726, 878, 497, 0, 0, 77, 282, 545, 0, 341, 0, 0, 248, 363, 0, 954, 0, 0, 0, 0, 0, 0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v146 : PLift (checkEntries (2^3650) r146 = true) :=
  ⟨by decide +kernel⟩

def r147 : List ℕ := [293, 0, 448, 26, 0, 808, 0, 985, 373, 1054, 306, 799, 425, 69, 866, 345, 37, 416, 101, 87, 152, 297, 0, 0, 21]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v147 : PLift (checkEntries (2^3675) r147 = true) :=
  ⟨by decide +kernel⟩

def r148 : List ℕ := [1090, 982, 0, 551, 63, 531, 0, 96, 109, 989, 971, 572, 16, 41, 509, 0, 0, 131, 444, 369, 110, 250, 0, 527, 0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v148 : PLift (checkEntries (2^3700) r148 = true) :=
  ⟨by decide +kernel⟩

def r149 : List ℕ := [0, 1008, 678, 243, 370, 176, 71, 745, 54, 517, 734, 242, 43, 0, 248, 192, 736, 694, 353, 419, 0, 607, 0, 0, 0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v149 : PLift (checkEntries (2^3725) r149 = true) :=
  ⟨by decide +kernel⟩

def r150 : List ℕ := [0, 529, 409, 0, 133, 212, 0, 0, 628, 995, 466, 915, 514, 0, 630, 225, 209, 125, 516, 287, 632, 457, 0, 415, 529]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v150 : PLift (checkEntries (2^3750) r150 = true) :=
  ⟨by decide +kernel⟩

def r151 : List ℕ := [0, 0, 88, 225, 417, 128, 0, 205, 0, 0, 996, 0, 0, 486, 107, 0, 0, 564, 3, 370, 280, 308, 0, 45, 320]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v151 : PLift (checkEntries (2^3775) r151 = true) :=
  ⟨by decide +kernel⟩

def r152 : List ℕ := [946, 236, 0, 824, 325, 0, 591, 262, 0, 173, 327, 416, 508, 80, 0, 0, 659, 120, 703, 534, 0, 0, 457, 0, 0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v152 : PLift (checkEntries (2^3800) r152 = true) :=
  ⟨by decide +kernel⟩

def r153 : List ℕ := [0, 395, 808, 927, 0, 184, 427, 0, 0, 53, 0, 0, 0, 51, 0, 152, 949, 7, 707, 0, 357, 164, 735, 0, 0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v153 : PLift (checkEntries (2^3825) r153 = true) :=
  ⟨by decide +kernel⟩

def r154 : List ℕ := [89, 200, 603, 73, 56, 122, 486, 365, 641, 78, 27, 0, 0, 72, 0, 665, 0, 0, 0, 589, 41, 514, 402, 386, 422]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v154 : PLift (checkEntries (2^3850) r154 = true) :=
  ⟨by decide +kernel⟩

def r155 : List ℕ := [890, 0, 0, 66, 473, 0, 0, 722, 77, 325, 0, 157, 1050, 530, 69, 1123, 1093, 626, 0, 405, 295, 241, 758, 361, 1155]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v155 : PLift (checkEntries (2^3875) r155 = true) :=
  ⟨by decide +kernel⟩

def r156 : List ℕ := [166, 187, 243, 201, 10, 236, 0, 400, 0, 958, 279, 146, 0, 0, 953, 911, 281, 0, 0, 241, 0, 260, 0, 0, 0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v156 : PLift (checkEntries (2^3900) r156 = true) :=
  ⟨by decide +kernel⟩

def r157 : List ℕ := [0, 212, 257, 359, 662, 907, 1146, 213, 74, 177, 834, 644, 0, 415, 93, 273, 0, 0, 869, 991, 94, 308, 288, 0, 460]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v157 : PLift (checkEntries (2^3925) r157 = true) :=
  ⟨by decide +kernel⟩

def r158 : List ℕ := [441, 25, 633, 977, 0, 0, 0, 0, 791, 98, 269, 328, 621, 0, 0, 1113, 220, 774, 38, 0, 1063, 0, 949, 35, 237]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v158 : PLift (checkEntries (2^3950) r158 = true) :=
  ⟨by decide +kernel⟩

def r159 : List ℕ := [138, 0, 0, 703, 912, 531, 106, 719, 614, 0, 0, 1111, 0, 721, 413, 209, 0, 0, 0, 649, 702, 162, 0, 454, 27]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v159 : PLift (checkEntries (2^3975) r159 = true) :=
  ⟨by decide +kernel⟩

def r160 : List ℕ := [0, 704, 41, 853, 440, 29, 163, 768, 799, 639, 442, 31, 400, 315, 0, 763, 1011, 63, 27, 451, 523, 4, 0, 206, 855]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v160 : PLift (checkEntries (2^4000) r160 = true) :=
  ⟨by decide +kernel⟩

def r161 : List ℕ := [452, 239, 1106, 1087, 0, 0, 261, 426, 535, 301, 59, 449, 327, 0, 1141, 2, 400, 188, 378, 0, 836, 742, 524, 0, 0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v161 : PLift (checkEntries (2^4025) r161 = true) :=
  ⟨by decide +kernel⟩

def r162 : List ℕ := [60, 842, 294, 907, 0, 0, 0, 757, 0, 463, 307, 0, 29, 0, 0, 1064, 417, 1002, 122, 0, 0, 761, 332, 637, 0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v162 : PLift (checkEntries (2^4050) r162 = true) :=
  ⟨by decide +kernel⟩

def r163 : List ℕ := [0, 0, 912, 930, 1195, 0, 0, 1033, 576, 1224, 0, 468, 353, 491, 906, 234, 732, 992, 582, 48, 445, 939, 1227, 195, 851]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v163 : PLift (checkEntries (2^4075) r163 = true) :=
  ⟨by decide +kernel⟩

def r164 : List ℕ := [1090, 0, 785, 102, 254, 0, 441, 0, 835, 525, 0, 510, 0, 703, 488, 424, 0, 0, 0, 705, 956, 236, 0, 0, 42]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v164 : PLift (checkEntries (2^4100) r164 = true) :=
  ⟨by decide +kernel⟩

def r165 : List ℕ := [0, 1185, 0, 1086, 25, 0, 83, 164, 0, 0, 0, 275, 0, 188, 76, 0, 0, 0, 0, 40, 0, 0, 362, 841, 0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v165 : PLift (checkEntries (2^4125) r165 = true) :=
  ⟨by decide +kernel⟩

def r166 : List ℕ := [1062, 305, 0, 0, 0, 658, 0, 0, 87, 373, 0, 399, 0, 0, 870, 109, 67, 461, 0, 790, 1134, 111, 0, 395, 431]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v166 : PLift (checkEntries (2^4150) r166 = true) :=
  ⟨by decide +kernel⟩

def r167 : List ℕ := [90, 1095, 369, 130, 100, 825, 1195, 202, 463, 0, 0, 25, 976, 0, 58, 1135, 313, 0, 0, 1183, 40, 934, 0, 0, 137]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v167 : PLift (checkEntries (2^4175) r167 = true) :=
  ⟨by decide +kernel⟩

def r168 : List ℕ := [795, 476, 308, 1135, 0, 0, 1061, 0, 310, 0, 463, 0, 484, 243, 330, 720, 704, 0, 1015, 29, 406, 0, 0, 0, 0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v168 : PLift (checkEntries (2^4200) r168 = true) :=
  ⟨by decide +kernel⟩

def r169 : List ℕ := [1119, 13, 0, 1038, 0, 58, 254, 748, 0, 1113, 0, 128, 689, 647, 0, 273, 0, 1147, 543, 0, 614, 888, 131, 1082, 0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v169 : PLift (checkEntries (2^4225) r169 = true) :=
  ⟨by decide +kernel⟩

def r170 : List ℕ := [1127, 616, 0, 151, 0, 362, 0, 0, 240, 1063, 811, 0, 55, 199, 0, 0, 1041, 1176, 547, 320, 131, 0, 493, 177, 1040]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v170 : PLift (checkEntries (2^4250) r170 = true) :=
  ⟨by decide +kernel⟩

def r171 : List ℕ := [409, 5, 1208, 0, 0, 441, 1224, 630, 343, 747, 0, 977, 811, 0, 0, 72, 0, 0, 0, 0, 1057, 0, 154, 0, 0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v171 : PLift (checkEntries (2^4275) r171 = true) :=
  ⟨by decide +kernel⟩

def r172 : List ℕ := [664, 653, 725, 131, 0, 840, 0, 706, 244, 0, 0, 470, 14, 707, 0, 1063, 0, 278, 15, 428, 0, 616, 573, 828, 410]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v172 : PLift (checkEntries (2^4300) r172 = true) :=
  ⟨by decide +kernel⟩

def r173 : List ℕ := [1010, 0, 618, 196, 849, 0, 116, 282, 646, 797, 0, 0, 435, 1082, 0, 0, 196, 0, 212, 937, 0, 160, 1124, 717, 471]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v173 : PLift (checkEntries (2^4325) r173 = true) :=
  ⟨by decide +kernel⟩

def r174 : List ℕ := [420, 0, 488, 192, 0, 824, 337, 0, 688, 208, 0, 0, 415, 0, 706, 0, 0, 316, 411, 0, 1289, 580, 0, 853, 808]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v174 : PLift (checkEntries (2^4350) r174 = true) :=
  ⟨by decide +kernel⟩

def r175 : List ℕ := [448, 506, 178, 647, 192, 872, 816, 508, 357, 929, 0, 416, 0, 397, 0, 0, 1240, 760, 547, 0, 145, 0, 209, 761, 1313]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v175 : PLift (checkEntries (2^4375) r175 = true) :=
  ⟨by decide +kernel⟩

def r176 : List ℕ := [0, 0, 0, 1105, 0, 0, 132, 176, 554, 1252, 980, 0, 534, 481, 920, 0, 25, 839, 215, 376, 1322, 623, 0, 432, 0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v176 : PLift (checkEntries (2^4400) r176 = true) :=
  ⟨by decide +kernel⟩

def r177 : List ℕ := [756, 1188, 0, 0, 350, 139, 466, 229, 792, 1107, 51, 129, 0, 883, 186, 320, 1148, 407, 617, 0, 675, 696, 684, 409, 1016]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v177 : PLift (checkEntries (2^4425) r177 = true) :=
  ⟨by decide +kernel⟩

def r178 : List ℕ := [401, 911, 546, 1243, 0, 0, 190, 0, 0, 238, 0, 1305, 0, 795, 0, 0, 1086, 0, 1112, 261, 688, 167, 0, 132, 713]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v178 : PLift (checkEntries (2^4450) r178 = true) :=
  ⟨by decide +kernel⟩

def r179 : List ℕ := [1309, 0, 1324, 36, 100, 423, 480, 97, 0, 157, 301, 252, 0, 787, 555, 442, 921, 598, 0, 58, 452, 364, 241, 265, 0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v179 : PLift (checkEntries (2^4475) r179 = true) :=
  ⟨by decide +kernel⟩

def r180 : List ℕ := [1333, 497, 307, 0, 0, 230, 0, 1034, 0, 15, 0, 1044, 63, 1025, 1252, 1232, 446, 0, 1138, 0, 0, 95, 448, 260, 596]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v180 : PLift (checkEntries (2^4500) r180 = true) :=
  ⟨by decide +kernel⟩

def r181 : List ℕ := [0, 222, 3, 0, 344, 0, 0, 0, 366, 0, 0, 0, 0, 576, 1252, 2, 0, 0, 159, 578, 229, 800, 150, 0, 140]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v181 : PLift (checkEntries (2^4525) r181 = true) :=
  ⟨by decide +kernel⟩

def r182 : List ℕ := [0, 331, 708, 318, 744, 814, 165, 0, 997, 265, 1139, 1094, 0, 0, 1062, 118, 400, 820, 0, 1288, 492, 710, 0, 12, 849]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v182 : PLift (checkEntries (2^4550) r182 = true) :=
  ⟨by decide +kernel⟩

def r183 : List ℕ := [237, 0, 102, 959, 0, 438, 0, 1111, 130, 536, 427, 0, 521, 986, 1031, 0, 364, 0, 603, 734, 6, 0, 529, 596, 1129]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v183 : PLift (checkEntries (2^4575) r183 = true) :=
  ⟨by decide +kernel⟩

def r184 : List ℕ := [645, 168, 582, 811, 495, 0, 218, 105, 0, 181, 497, 774, 11, 0, 481, 0, 0, 1016, 25, 209, 173, 768, 0, 736, 0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v184 : PLift (checkEntries (2^4600) r184 = true) :=
  ⟨by decide +kernel⟩

def r185 : List ℕ := [65, 579, 129, 592, 166, 817, 0, 1387, 689, 500, 168, 707, 1079, 843, 300, 353, 741, 161, 1080, 0, 0, 543, 0, 0, 802]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v185 : PLift (checkEntries (2^4625) r185 = true) :=
  ⟨by decide +kernel⟩

def r186 : List ℕ := [0, 616, 136, 1280, 551, 0, 0, 961, 377, 24, 34, 1308, 0, 851, 519, 41, 884, 0, 0, 434, 580, 563, 0, 0, 1110]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v186 : PLift (checkEntries (2^4650) r186 = true) :=
  ⟨by decide +kernel⟩

def r187 : List ℕ := [254, 422, 696, 480, 150, 437, 0, 779, 0, 581, 73, 0, 1137, 0, 773, 898, 130, 1091, 877, 0, 304, 234, 1321, 244, 0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v187 : PLift (checkEntries (2^4675) r187 = true) :=
  ⟨by decide +kernel⟩

def r188 : List ℕ := [1336, 0, 0, 64, 335, 0, 598, 0, 865, 545, 764, 748, 193, 822, 229, 0, 0, 115, 9, 1182, 501, 0, 754, 1232, 922]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v188 : PLift (checkEntries (2^4700) r188 = true) :=
  ⟨by decide +kernel⟩

def r189 : List ℕ := [1208, 31, 469, 908, 1187, 431, 664, 455, 583, 1118, 441, 0, 958, 631, 0, 0, 595, 836, 0, 193, 583, 785, 0, 344, 1420]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v189 : PLift (checkEntries (2^4725) r189 = true) :=
  ⟨by decide +kernel⟩

def r190 : List ℕ := [96, 125, 112, 766, 384, 139, 228, 146, 23, 624, 0, 555, 1229, 736, 214, 0, 0, 877, 1091, 0, 79, 264, 427, 275, 172]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v190 : PLift (checkEntries (2^4750) r190 = true) :=
  ⟨by decide +kernel⟩

def r191 : List ℕ := [413, 109, 16, 0, 1409, 1003, 7, 0, 0, 807, 233, 0, 289, 498, 0, 797, 965, 1174, 941, 288, 0, 660, 696, 729, 943]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v191 : PLift (checkEntries (2^4775) r191 = true) :=
  ⟨by decide +kernel⟩

def r192 : List ℕ := [418, 0, 1356, 1148, 1115, 1225, 0, 713, 277, 145, 252, 562, 233, 59, 1018, 0, 1380, 183, 58, 728, 311, 0, 565, 1222, 251]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v192 : PLift (checkEntries (2^4800) r192 = true) :=
  ⟨by decide +kernel⟩

def r193 : List ℕ := [149, 172, 0, 0, 569, 546, 494, 818, 1404, 678, 0, 1069, 185, 1264, 1132, 680, 117, 6, 308, 0, 261, 62, 5, 795, 0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v193 : PLift (checkEntries (2^4825) r193 = true) :=
  ⟨by decide +kernel⟩

def r194 : List ℕ := [1250, 453, 407, 0, 315, 56, 207, 554, 0, 0, 736, 1144, 436, 1284, 282, 0, 0, 0, 947, 406, 1079, 218, 0, 696, 448]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v194 : PLift (checkEntries (2^4850) r194 = true) :=
  ⟨by decide +kernel⟩

def r195 : List ℕ := [0, 78, 462, 68, 654, 449, 826, 1271, 463, 357, 521, 0, 0, 0, 312, 450, 1284, 63, 351, 0, 314, 207, 0, 492, 341]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v195 : PLift (checkEntries (2^4875) r195 = true) :=
  ⟨by decide +kernel⟩

def r196 : List ℕ := [778, 550, 1041, 451, 1189, 1170, 959, 445, 1444, 776, 1285, 525, 402, 447, 278, 262, 626, 997, 404, 776, 178, 803, 218, 463, 792]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v196 : PLift (checkEntries (2^4900) r196 = true) :=
  ⟨by decide +kernel⟩

def r197 : List ℕ := [642, 431, 0, 0, 362, 0, 0, 144, 500, 1157, 388, 686, 0, 46, 0, 847, 389, 612, 0, 899, 100, 1074, 685, 974, 512]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v197 : PLift (checkEntries (2^4925) r197 = true) :=
  ⟨by decide +kernel⟩

def r198 : List ℕ := [221, 0, 523, 716, 0, 514, 0, 1149, 322, 1100, 1073, 1215, 0, 188, 0, 479, 993, 414, 0, 25, 961, 703, 91, 966, 0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v198 : PLift (checkEntries (2^4950) r198 = true) :=
  ⟨by decide +kernel⟩

def r199 : List ℕ := [44, 809, 489, 92, 557, 15, 77, 0, 100, 0, 499, 616, 566, 0, 0, 1232, 363, 590, 390, 0, 288, 0, 644, 0, 238]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v199 : PLift (checkEntries (2^4975) r199 = true) :=
  ⟨by decide +kernel⟩

def r200 : List ℕ := [1342, 575, 175, 0, 884, 0, 0, 1307, 0, 966, 1264, 1461, 1204, 825, 236, 678, 392, 0, 773, 666, 0, 351, 437, 81, 10]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v200 : PLift (checkEntries (2^5000) r200 = true) :=
  ⟨by decide +kernel⟩

def r201 : List ℕ := [184, 1327, 0, 284, 0, 617, 0, 409, 1162, 641, 228, 22, 0, 1373, 95, 2, 0, 1067, 0, 1219, 916, 0, 0, 1129, 1170]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v201 : PLift (checkEntries (2^5025) r201 = true) :=
  ⟨by decide +kernel⟩

def r202 : List ℕ := [595, 748, 0, 459, 0, 666, 596, 0, 1235, 660, 619, 837, 0, 355, 117, 0, 137, 919, 0, 0, 0, 0, 161, 165, 430]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v202 : PLift (checkEntries (2^5050) r202 = true) :=
  ⟨by decide +kernel⟩

def r203 : List ℕ := [987, 0, 0, 86, 504, 0, 0, 0, 173, 0, 0, 259, 849, 208, 0, 1019, 0, 58, 821, 1398, 1015, 170, 188, 391, 1190]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v203 : PLift (checkEntries (2^5075) r203 = true) :=
  ⟨by decide +kernel⟩

def r204 : List ℕ := [923, 415, 0, 0, 388, 379, 1225, 99, 465, 200, 231, 380, 0, 754, 539, 1521, 150, 356, 1424, 529, 0, 396, 321, 108, 0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v204 : PLift (checkEntries (2^5100) r204 = true) :=
  ⟨by decide +kernel⟩

def r205 : List ℕ := [1283, 517, 287, 0, 89, 1521, 158, 0, 554, 312, 674, 810, 813, 851, 0, 453, 0, 0, 226, 517, 785, 308, 0, 709, 958]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v205 : PLift (checkEntries (2^5125) r205 = true) :=
  ⟨by decide +kernel⟩

def r206 : List ℕ := [7, 96, 586, 0, 0, 35, 1240, 1316, 1146, 366, 617, 85, 0, 381, 187, 322, 619, 539, 588, 185, 1037, 1222, 0, 288, 805]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v206 : PLift (checkEntries (2^5150) r206 = true) :=
  ⟨by decide +kernel⟩

def r207 : List ℕ := [925, 0, 327, 624, 0, 635, 0, 0, 285, 660, 778, 262, 378, 980, 835, 1508, 0, 571, 0, 10, 1364, 79, 0, 394, 0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v207 : PLift (checkEntries (2^5175) r207 = true) :=
  ⟨by decide +kernel⟩

def r208 : List ℕ := [1181, 497, 0, 318, 567, 222, 164, 805, 365, 41, 584, 1042, 1221, 33, 534, 228, 4, 233, 928, 35, 679, 0, 371, 31, 703]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v208 : PLift (checkEntries (2^5200) r208 = true) :=
  ⟨by decide +kernel⟩

def r209 : List ℕ := [66, 0, 349, 329, 247, 19, 474, 0, 0, 0, 128, 21, 0, 215, 0, 582, 0, 654, 387, 0, 0, 1235, 1091, 351, 1298]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v209 : PLift (checkEntries (2^5225) r209 = true) :=
  ⟨by decide +kernel⟩

def r210 : List ℕ := [780, 251, 80, 828, 888, 1495, 613, 416, 541, 51, 1467, 526, 501, 0, 513, 721, 353, 1550, 130, 892, 635, 0, 736, 357, 537]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v210 : PLift (checkEntries (2^5250) r210 = true) :=
  ⟨by decide +kernel⟩

def r211 : List ℕ := [428, 303, 844, 75, 0, 161, 0, 0, 632, 1275, 119, 22, 1230, 168, 732, 7, 292, 0, 0, 0, 0, 1162, 151, 240, 1457]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v211 : PLift (checkEntries (2^5275) r211 = true) :=
  ⟨by decide +kernel⟩

def r212 : List ℕ := [742, 477, 579, 1370, 813, 84, 51, 516, 1506, 0, 529, 975, 0, 1089, 889, 1211, 232, 387, 0, 0, 171, 0, 27, 728, 0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v212 : PLift (checkEntries (2^5300) r212 = true) :=
  ⟨by decide +kernel⟩

def r213 : List ℕ := [67, 688, 175, 208, 850, 669, 69, 0, 557, 174, 245, 220, 0, 924, 1475, 1035, 62, 461, 1236, 1285, 0, 0, 243, 297, 0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v213 : PLift (checkEntries (2^5325) r213 = true) :=
  ⟨by decide +kernel⟩

def r214 : List ℕ := [0, 0, 0, 881, 968, 1426, 0, 0, 0, 1038, 459, 810, 769, 940, 629, 1461, 148, 572, 0, 897, 77, 1257, 786, 878, 196]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v214 : PLift (checkEntries (2^5350) r214 = true) :=
  ⟨by decide +kernel⟩

def r215 : List ℕ := [1426, 702, 439, 1096, 0, 762, 259, 580, 0, 1229, 846, 0, 1603, 0, 370, 560, 480, 614, 1492, 1253, 642, 151, 168, 296, 853]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v215 : PLift (checkEntries (2^5375) r215 = true) :=
  ⟨by decide +kernel⟩

def r216 : List ℕ := [1255, 1219, 142, 1505, 1355, 863, 294, 1331, 33, 95, 1448, 589, 0, 716, 307, 562, 105, 1118, 762, 0, 0, 0, 405, 493, 1021]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v216 : PLift (checkEntries (2^5400) r216 = true) :=
  ⟨by decide +kernel⟩

def r217 : List ℕ := [0, 1360, 121, 0, 899, 354, 447, 112, 310, 0, 0, 356, 193, 773, 999, 650, 212, 1215, 0, 296, 302, 0, 541, 70, 0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v217 : PLift (checkEntries (2^5425) r217 = true) :=
  ⟨by decide +kernel⟩

def r218 : List ℕ := [962, 1089, 1177, 0, 707, 422, 893, 334, 815, 730, 46, 1267, 1469, 0, 232, 445, 926, 631, 0, 1626, 0, 465, 1257, 0, 157]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v218 : PLift (checkEntries (2^5450) r218 = true) :=
  ⟨by decide +kernel⟩

def r219 : List ℕ := [1396, 508, 557, 5, 0, 1583, 986, 61, 548, 0, 0, 983, 655, 209, 798, 616, 916, 670, 508, 1223, 0, 705, 918, 596, 0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v219 : PLift (checkEntries (2^5475) r219 = true) :=
  ⟨by decide +kernel⟩

def r220 : List ℕ := [768, 189, 482, 584, 615, 942, 0, 190, 873, 0, 346, 63, 0, 471, 1162, 0, 565, 205, 1359, 733, 770, 0, 0, 206, 803]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v220 : PLift (checkEntries (2^5500) r220 = true) :=
  ⟨by decide +kernel⟩

def r221 : List ℕ := [1649, 330, 131, 0, 0, 0, 1322, 848, 38, 933, 1553, 496, 442, 0, 1194, 2, 0, 760, 229, 0, 389, 1102, 113, 14, 1237]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v221 : PLift (checkEntries (2^5525) r221 = true) :=
  ⟨by decide +kernel⟩

def r222 : List ℕ := [794, 299, 477, 1281, 495, 343, 654, 322, 15, 885, 793, 442, 0, 62, 0, 921, 1338, 799, 596, 64, 0, 0, 307, 614, 0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v222 : PLift (checkEntries (2^5550) r222 = true) :=
  ⟨by decide +kernel⟩

def r223 : List ℕ := [564, 320, 0, 17, 0, 377, 668, 455, 0, 0, 0, 600, 182, 499, 644, 352, 967, 150, 1608, 56, 0, 53, 1428, 0, 0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v223 : PLift (checkEntries (2^5575) r223 = true) :=
  ⟨by decide +kernel⟩

def r224 : List ℕ := [1064, 193, 179, 0, 0, 659, 765, 77, 671, 187, 338, 1370, 1175, 0, 568, 0, 265, 195, 19, 1433, 220, 0, 508, 197, 395]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v224 : PLift (checkEntries (2^5600) r224 = true) :=
  ⟨by decide +kernel⟩

def r225 : List ℕ := [413, 439, 143, 409, 0, 1138, 358, 1201, 73, 986, 0, 0, 0, 259, 48, 97, 0, 111, 545, 11, 0, 0, 108, 471, 160]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v225 : PLift (checkEntries (2^5625) r225 = true) :=
  ⟨by decide +kernel⟩

def r226 : List ℕ := [96, 906, 0, 310, 0, 0, 98, 879, 204, 1093, 0, 0, 537, 638, 8, 132, 926, 52, 269, 0, 0, 1062, 0, 151, 1572]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v226 : PLift (checkEntries (2^5650) r226 = true) :=
  ⟨by decide +kernel⟩

def r227 : List ℕ := [1291, 125, 1084, 0, 53, 14, 0, 242, 1540, 0, 385, 507, 672, 754, 31, 100, 396, 0, 0, 1165, 453, 482, 1182, 822, 819]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v227 : PLift (checkEntries (2^5675) r227 = true) :=
  ⟨by decide +kernel⟩

def r228 : List ℕ := [1002, 340, 931, 0, 0, 548, 1069, 0, 1615, 208, 384, 40, 0, 404, 971, 210, 256, 140, 547, 127, 0, 212, 692, 741, 0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v228 : PLift (checkEntries (2^5700) r228 = true) :=
  ⟨by decide +kernel⟩

def r229 : List ℕ := [1074, 269, 0, 11, 73, 1366, 132, 807, 181, 234, 0, 536, 169, 1021, 69, 122, 416, 63, 0, 43, 615, 0, 0, 0, 475]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v229 : PLift (checkEntries (2^5725) r229 = true) :=
  ⟨by decide +kernel⟩

def r230 : List ℕ := [44, 940, 0, 156, 237, 477, 0, 583, 977, 0, 0, 122, 0, 81, 978, 68, 1231, 172, 321, 653, 78, 726, 0, 201, 1167]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v230 : PLift (checkEntries (2^5750) r230 = true) :=
  ⟨by decide +kernel⟩

def r231 : List ℕ := [181, 0, 1126, 71, 0, 5, 519, 1154, 1464, 407, 1237, 63, 1448, 1388, 1303, 0, 110, 80, 502, 714, 218, 1509, 210, 554, 0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v231 : PLift (checkEntries (2^5775) r231 = true) :=
  ⟨by decide +kernel⟩

def r232 : List ℕ := [1642, 0, 0, 0, 0, 176, 273, 1000, 0, 0, 243, 622, 877, 252, 465, 0, 831, 101, 331, 0, 542, 275, 0, 910, 1530]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v232 : PLift (checkEntries (2^5800) r232 = true) :=
  ⟨by decide +kernel⟩

def r233 : List ℕ := [149, 1089, 0, 350, 18, 310, 0, 1002, 474, 334, 19, 88, 1428, 958, 488, 33, 0, 1378, 448, 96, 0, 1288, 864, 286, 983]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v233 : PLift (checkEntries (2^5825) r233 = true) :=
  ⟨by decide +kernel⟩

def r234 : List ℕ := [890, 0, 21, 1145, 1270, 0, 1122, 1113, 1267, 0, 704, 0, 363, 184, 352, 402, 0, 276, 1108, 748, 0, 0, 1542, 720, 1300]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v234 : PLift (checkEntries (2^5850) r234 = true) :=
  ⟨by decide +kernel⟩

def r235 : List ℕ := [1150, 1132, 765, 0, 982, 0, 293, 125, 248, 1613, 1401, 311, 1034, 802, 90, 0, 169, 971, 996, 0, 1305, 298, 462, 1284, 0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v235 : PLift (checkEntries (2^5875) r235 = true) :=
  ⟨by decide +kernel⟩

def r236 : List ℕ := [250, 39, 117, 464, 802, 665, 0, 1516, 160, 1598, 60, 0, 1156, 0, 491, 702, 238, 1051, 0, 678, 971, 0, 352, 92, 514]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v236 : PLift (checkEntries (2^5900) r236 = true) :=
  ⟨by decide +kernel⟩

def r237 : List ℕ := [393, 1071, 0, 1208, 731, 1018, 165, 1113, 437, 619, 268, 0, 353, 515, 0, 416, 419, 1186, 102, 37, 0, 0, 324, 158, 279]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v237 : PLift (checkEntries (2^5925) r237 = true) :=
  ⟨by decide +kernel⟩

def r238 : List ℕ := [0, 321, 1263, 898, 694, 281, 1665, 507, 715, 28, 301, 0, 97, 586, 0, 450, 1503, 805, 98, 788, 748, 135, 899, 876, 339]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v238 : PLift (checkEntries (2^5950) r238 = true) :=
  ⟨by decide +kernel⟩

def r239 : List ℕ := [1081, 0, 0, 0, 49, 0, 1727, 1350, 0, 448, 1754, 370, 0, 175, 12, 0, 428, 372, 183, 0, 0, 104, 161, 374, 1770]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v239 : PLift (checkEntries (2^5975) r239 = true) :=
  ⟨by decide +kernel⟩

def r240 : List ℕ := [208, 483, 790, 36, 0, 299, 0, 1264, 678, 0, 0, 1323, 258, 857, 0, 837, 1411, 0, 24, 0, 1479, 872, 0, 0, 953]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v240 : PLift (checkEntries (2^6000) r240 = true) :=
  ⟨by decide +kernel⟩

def r241 : List ℕ := [0, 240, 787, 311, 640, 1317, 287, 242, 0, 17, 0, 260, 606, 551, 294, 2, 385, 262, 918, 379, 583, 95, 445, 0, 0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v241 : PLift (checkEntries (2^6025) r241 = true) :=
  ⟨by decide +kernel⟩

def r242 : List ℕ := [1190, 456, 209, 480, 1175, 1001, 573, 186, 210, 320, 392, 267, 756, 0, 1020, 0, 286, 1366, 757, 472, 863, 399, 0, 0, 1134]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v242 : PLift (checkEntries (2^6050) r242 = true) :=
  ⟨by decide +kernel⟩

def r243 : List ℕ := [1598, 356, 181, 0, 164, 1195, 747, 0, 0, 0, 0, 0, 483, 614, 1383, 433, 189, 392, 1016, 0, 1027, 110, 221, 843, 1014]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v243 : PLift (checkEntries (2^6075) r243 = true) :=
  ⟨by decide +kernel⟩

def r244 : List ℕ := [1066, 1588, 243, 1356, 889, 122, 0, 338, 609, 239, 1178, 75, 1020, 1253, 581, 0, 0, 150, 104, 65, 837, 1636, 953, 1107, 0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v244 : PLift (checkEntries (2^6100) r244 = true) :=
  ⟨by decide +kernel⟩

def r245 : List ℕ := [457, 0, 26, 1578, 1109, 0, 585, 856, 806, 263, 527, 779, 966, 217, 1321, 1276, 480, 756, 0, 945, 0, 1042, 683, 1293, 676]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v245 : PLift (checkEntries (2^6125) r245 = true) :=
  ⟨by decide +kernel⟩

def r246 : List ℕ := [1149, 0, 1349, 684, 0, 422, 51, 566, 1359, 64, 1252, 596, 202, 858, 75, 33, 1477, 286, 275, 239, 1768, 69, 10, 108, 202]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v246 : PLift (checkEntries (2^6150) r246 = true) :=
  ⟨by decide +kernel⟩

def r247 : List ℕ := [0, 0, 162, 1096, 110, 269, 349, 659, 855, 1659, 0, 448, 351, 1563, 1030, 0, 173, 854, 295, 997, 0, 371, 1539, 51, 297]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v247 : PLift (checkEntries (2^6175) r247 = true) :=
  ⟨by decide +kernel⟩

def r248 : List ℕ := [213, 0, 0, 0, 430, 729, 46, 0, 0, 0, 1677, 1850, 700, 585, 804, 273, 0, 1203, 15, 587, 0, 274, 1320, 0, 167]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v248 : PLift (checkEntries (2^6200) r248 = true) :=
  ⟨by decide +kernel⟩

def r249 : List ℕ := [183, 1451, 1302, 374, 1086, 0, 0, 814, 382, 690, 608, 201, 10, 59, 0, 859, 949, 189, 242, 0, 1363, 1493, 978, 876, 0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v249 : PLift (checkEntries (2^6225) r249 = true) :=
  ⟨by decide +kernel⟩

def r250 : List ℕ := [11, 1059, 1169, 386, 1370, 771, 1337, 1246, 1621, 471, 768, 515, 698, 137, 1580, 252, 289, 1218, 278, 1787, 0, 808, 166, 0, 89]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v250 : PLift (checkEntries (2^6250) r250 = true) :=
  ⟨by decide +kernel⟩

def r251 : List ℕ := [663, 387, 918, 1747, 1414, 1192, 290, 94, 235, 0, 0, 354, 799, 1445, 0, 109, 723, 271, 3, 1789, 0, 937, 763, 299, 202]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v251 : PLift (checkEntries (2^6275) r251 = true) :=
  ⟨by decide +kernel⟩

def r252 : List ℕ := [1169, 128, 1709, 1014, 409, 875, 627, 283, 59, 706, 914, 89, 231, 288, 1027, 1671, 6, 1229, 644, 492, 137, 1834, 901, 0, 658]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v252 : PLift (checkEntries (2^6300) r252 = true) :=
  ⟨by decide +kernel⟩

def r253 : List ℕ := [1312, 1158, 332, 0, 0, 191, 971, 30, 485, 699, 0, 0, 342, 0, 926, 375, 1324, 0, 1302, 268, 0, 1125, 938, 0, 729]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v253 : PLift (checkEntries (2^6325) r253 = true) :=
  ⟨by decide +kernel⟩

def r254 : List ℕ := [1547, 0, 764, 0, 377, 13, 665, 463, 831, 1764, 369, 234, 755, 469, 959, 158, 482, 1431, 102, 56, 0, 0, 0, 0, 1141]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v254 : PLift (checkEntries (2^6350) r254 = true) :=
  ⟨by decide +kernel⟩

def r255 : List ℕ := [0, 537, 659, 716, 965, 708, 0, 546, 377, 507, 19, 473, 1607, 1107, 104, 195, 481, 0, 1315, 790, 1476, 169, 478, 1541, 203]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v255 : PLift (checkEntries (2^6375) r255 = true) :=
  ⟨by decide +kernel⟩

def r256 : List ℕ := [783, 129, 1195, 199, 47, 1440, 324, 1756, 518, 1160, 322, 1168, 370, 51, 77, 0, 451, 1170, 50, 1056, 248, 0, 1249, 954, 0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v256 : PLift (checkEntries (2^6400) r256 = true) :=
  ⟨by decide +kernel⟩

def r257 : List ℕ := [330, 360, 48, 675, 1700, 634, 332, 30, 0, 1044, 633, 293, 0, 43, 147, 417, 1825, 694, 39, 800, 149, 621, 543, 9, 575]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v257 : PLift (checkEntries (2^6425) r257 = true) :=
  ⟨by decide +kernel⟩

def r258 : List ℕ := [1581, 620, 679, 1871, 282, 783, 904, 580, 0, 0, 1428, 0, 987, 581, 0, 395, 1053, 682, 534, 522, 1919, 634, 1876, 112, 1371]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v258 : PLift (checkEntries (2^6450) r258 = true) :=
  ⟨by decide +kernel⟩

def r259 : List ℕ := [0, 1733, 693, 1892, 0, 1509, 791, 984, 1392, 0, 0, 551, 836, 1309, 627, 434, 0, 1700, 446, 1085, 0, 914, 58, 481, 385]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v259 : PLift (checkEntries (2^6475) r259 = true) :=
  ⟨by decide +kernel⟩

def r260 : List ℕ := [0, 1850, 355, 0, 478, 125, 788, 198, 1231, 1788, 0, 127, 1167, 1004, 0, 0, 346, 129, 118, 111, 1330, 638, 1279, 58, 215]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v260 : PLift (checkEntries (2^6500) r260 = true) :=
  ⟨by decide +kernel⟩

def r261 : List ℕ := [0, 50, 574, 780, 0, 1107, 445, 732, 850, 294, 536, 344, 1121, 0, 340, 2, 1051, 460, 507, 285, 822, 47, 318, 483, 519]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v261 : PLift (checkEntries (2^6525) r261 = true) :=
  ⟨by decide +kernel⟩

def r262 : List ℕ := [847, 0, 154, 60, 1584, 1154, 1037, 222, 0, 0, 1746, 1071, 380, 47, 211, 148, 0, 1607, 260, 49, 431, 895, 1535, 1118, 647]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v262 : PLift (checkEntries (2^6550) r262 = true) :=
  ⟨by decide +kernel⟩

def r263 : List ℕ := [571, 1164, 698, 21, 0, 649, 38, 1089, 472, 1384, 1414, 1002, 39, 985, 937, 0, 452, 1295, 0, 470, 1356, 66, 1760, 1118, 1050]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v263 : PLift (checkEntries (2^6575) r263 = true) :=
  ⟨by decide +kernel⟩

def r264 : List ℕ := [0, 512, 6, 369, 1616, 1329, 30, 893, 0, 184, 837, 1324, 1276, 0, 0, 909, 0, 0, 542, 0, 1618, 133, 114, 1625, 0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v264 : PLift (checkEntries (2^6600) r264 = true) :=
  ⟨by decide +kernel⟩

def r265 : List ℕ := [589, 225, 217, 695, 380, 0, 71, 1332, 1501, 269, 532, 1901, 14, 1574, 38, 1511, 32, 0, 1338, 111, 0, 211, 226, 0, 1292]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v265 : PLift (checkEntries (2^6625) r265 = true) :=
  ⟨by decide +kernel⟩

def r266 : List ℕ := [609, 0, 212, 0, 80, 1372, 789, 1358, 829, 1669, 22, 310, 275, 1165, 301, 0, 24, 0, 132, 1037, 1338, 457, 402, 1258, 345]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v266 : PLift (checkEntries (2^6650) r266 = true) :=
  ⟨by decide +kernel⟩

def r267 : List ℕ := [179, 203, 1802, 534, 1544, 991, 956, 1881, 860, 0, 366, 577, 282, 685, 1971, 209, 706, 281, 404, 934, 1776, 681, 451, 217, 0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v267 : PLift (checkEntries (2^6675) r267 = true) :=
  ⟨by decide +kernel⟩

def r268 : List ℕ := [169, 1345, 342, 550, 964, 1401, 1409, 0, 394, 1568, 319, 752, 1261, 0, 1054, 0, 75, 679, 1440, 805, 1301, 615, 1693, 0, 658]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v268 : PLift (checkEntries (2^6700) r268 = true) :=
  ⟨by decide +kernel⟩

def r269 : List ℕ := [1750, 0, 153, 1694, 1219, 1794, 952, 1080, 948, 62, 1221, 47, 0, 590, 1131, 0, 161, 37, 0, 1248, 493, 1123, 181, 0, 378]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v269 : PLift (checkEntries (2^6725) r269 = true) :=
  ⟨by decide +kernel⟩

def r270 : List ℕ := [318, 465, 1268, 9, 791, 1306, 424, 496, 677, 323, 0, 0, 262, 1722, 246, 428, 783, 413, 1905, 280, 0, 1694, 1362, 276, 1768]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v270 : PLift (checkEntries (2^6750) r270 = true) :=
  ⟨by decide +kernel⟩

def r271 : List ℕ := [1168, 871, 2011, 749, 1080, 0, 360, 174, 704, 0, 0, 754, 95, 0, 691, 438, 108, 539, 1162, 0, 0, 0, 681, 175, 758]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v271 : PLift (checkEntries (2^6775) r271 = true) :=
  ⟨by decide +kernel⟩

def r272 : List ℕ := [732, 441, 19, 261, 34, 0, 447, 1089, 351, 0, 36, 115, 25, 1420, 249, 732, 359, 1255, 297, 128, 908, 1375, 1148, 677, 627]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v272 : PLift (checkEntries (2^6800) r272 = true) :=
  ⟨by decide +kernel⟩

def r273 : List ℕ := [45, 276, 978, 521, 1011, 182, 450, 186, 1665, 463, 785, 334, 452, 205, 0, 1458, 682, 113, 738, 97, 1791, 1567, 1646, 371, 649]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v273 : PLift (checkEntries (2^6825) r273 = true) :=
  ⟨by decide +kernel⟩

def r274 : List ℕ := [1330, 72, 806, 0, 762, 876, 1035, 340, 0, 0, 1467, 1629, 0, 142, 89, 1090, 161, 966, 0, 0, 1097, 1157, 0, 0, 0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v274 : PLift (checkEntries (2^6850) r274 = true) :=
  ⟨by decide +kernel⟩

def r275 : List ℕ := [96, 766, 979, 151, 373, 349, 1431, 1391, 545, 924, 139, 898, 1033, 1505, 1010, 1598, 1087, 692, 0, 272, 1975, 1382, 31, 179, 104]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v275 : PLift (checkEntries (2^6875) r275 = true) :=
  ⟨by decide +kernel⟩

def r276 : List ℕ := [1035, 1977, 1392, 494, 1100, 223, 0, 935, 0, 0, 1483, 453, 1579, 538, 256, 88, 1243, 1201, 117, 0, 1590, 2013, 46, 806, 344]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v276 : PLift (checkEntries (2^6900) r276 = true) :=
  ⟨by decide +kernel⟩

def r277 : List ℕ := [463, 250, 1025, 1627, 546, 967, 333, 166, 0, 143, 0, 1485, 1835, 168, 1040, 220, 189, 242, 74, 63, 1179, 710, 365, 147, 31]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v277 : PLift (checkEntries (2^6925) r277 = true) :=
  ⟨by decide +kernel⟩

def r278 : List ℕ := [135, 169, 0, 367, 216, 16, 137, 1079, 542, 111, 377, 481, 15, 1045, 0, 0, 1864, 184, 908, 812, 362, 625, 0, 2066, 1102]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v278 : PLift (checkEntries (2^6950) r278 = true) :=
  ⟨by decide +kernel⟩

def r279 : List ℕ := [1629, 588, 162, 1304, 408, 255, 0, 652, 272, 0, 1241, 1225, 600, 384, 167, 1400, 581, 1070, 218, 1555, 214, 13, 1199, 2067, 168]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v279 : PLift (checkEntries (2^6975) r279 = true) :=
  ⟨by decide +kernel⟩

def r280 : List ℕ := [593, 28, 1854, 1760, 69, 2064, 1633, 245, 646, 238, 2101, 1049, 744, 0, 260, 752, 0, 410, 475, 0, 603, 0, 196, 105, 191]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v280 : PLift (checkEntries (2^7000) r280 = true) :=
  ⟨by decide +kernel⟩

def r281 : List ℕ := [0, 0, 3, 593, 1235, 282, 383, 1160, 233, 973, 1073, 0, 385, 0, 71, 2, 0, 595, 0, 610, 118, 993, 977, 253, 0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v281 : PLift (checkEntries (2^7025) r281 = true) :=
  ⟨by decide +kernel⟩

def r282 : List ℕ := [0, 775, 871, 194, 299, 370, 303, 0, 1498, 134, 89, 274, 0, 353, 0, 1122, 588, 593, 214, 1675, 555, 0, 377, 1626, 0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v282 : PLift (checkEntries (2^7050) r282 = true) :=
  ⟨by decide +kernel⟩

def r283 : List ℕ := [701, 521, 133, 693, 0, 462, 1810, 848, 0, 751, 2004, 1372, 1014, 357, 1885, 1130, 347, 794, 1939, 1261, 322, 598, 0, 461, 1602]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v283 : PLift (checkEntries (2^7075) r283 = true) :=
  ⟨by decide +kernel⟩

def r284 : List ℕ := [1141, 414, 240, 424, 706, 1616, 1142, 109, 1352, 82, 306, 2082, 949, 0, 279, 0, 1682, 352, 61, 688, 742, 566, 629, 781, 10]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v284 : PLift (checkEntries (2^7100) r284 = true) :=
  ⟨by decide +kernel⟩

def r285 : List ℕ := [542, 161, 907, 1818, 1822, 1186, 462, 1290, 492, 749, 829, 0, 0, 151, 196, 729, 1448, 360, 391, 69, 0, 245, 0, 361, 832]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v285 : PLift (checkEntries (2^7125) r285 = true) :=
  ⟨by decide +kernel⟩

def r286 : List ℕ := [0, 113, 247, 1655, 1249, 916, 434, 1049, 1363, 607, 1637, 2104, 824, 338, 155, 50, 45, 651, 459, 70, 1173, 114, 1125, 310, 91]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v286 : PLift (checkEntries (2^7150) r286 = true) :=
  ⟨by decide +kernel⟩

def r287 : List ℕ := [1500, 990, 1906, 1127, 312, 930, 450, 493, 0, 132, 1319, 932, 0, 434, 127, 904, 215, 924, 338, 847, 0, 291, 161, 531, 0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v287 : PLift (checkEntries (2^7175) r287 = true) :=
  ⟨by decide +kernel⟩

def r288 : List ℕ := [2114, 0, 0, 628, 754, 196, 292, 910, 0, 580, 1647, 87, 0, 0, 462, 1959, 1855, 271, 765, 1252, 945, 1119, 809, 590, 1974]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v288 : PLift (checkEntries (2^7200) r288 = true) :=
  ⟨by decide +kernel⟩

def r289 : List ℕ := [0, 1509, 627, 303, 1178, 0, 838, 0, 1571, 1342, 382, 831, 1233, 1228, 2115, 139, 0, 0, 817, 0, 1011, 1055, 637, 1678, 1702]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v289 : PLift (checkEntries (2^7225) r289 = true) :=
  ⟨by decide +kernel⟩

def r290 : List ℕ := [247, 969, 1200, 561, 37, 481, 302, 0, 517, 283, 300, 0, 533, 0, 0, 468, 1838, 635, 0, 322, 257, 847, 481, 0, 0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v290 : PLift (checkEntries (2^7250) r290 = true) :=
  ⟨by decide +kernel⟩

def r291 : List ℕ := [381, 1872, 999, 74, 0, 1406, 129, 36, 638, 241, 998, 0, 376, 695, 101, 1626, 1497, 732, 230, 71, 152, 396, 665, 1332, 0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v291 : PLift (checkEntries (2^7275) r291 = true) :=
  ⟨by decide +kernel⟩

def r292 : List ℕ := [826, 246, 676, 532, 550, 41, 210, 1063, 1722, 1799, 1611, 806, 262, 750, 1282, 156, 1607, 1669, 344, 1933, 1388, 444, 408, 0, 1000]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v292 : PLift (checkEntries (2^7300) r292 = true) :=
  ⟨by decide +kernel⟩

def r293 : List ℕ := [573, 45, 1453, 692, 234, 0, 1998, 1570, 616, 1878, 1452, 0, 1614, 857, 602, 1118, 137, 1442, 1348, 444, 0, 1389, 263, 852, 216]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v293 : PLift (checkEntries (2^7325) r293 = true) :=
  ⟨by decide +kernel⟩

def r294 : List ℕ := [546, 387, 0, 1072, 267, 1094, 1036, 294, 44, 226, 1002, 957, 217, 2087, 901, 207, 1634, 0, 0, 442, 89, 0, 1110, 952, 361]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v294 : PLift (checkEntries (2^7350) r294 = true) :=
  ⟨by decide +kernel⟩

def r295 : List ℕ := [291, 642, 1825, 759, 430, 172, 0, 765, 2149, 1644, 1451, 1167, 0, 1040, 850, 163, 1037, 0, 290, 682, 668, 1019, 162, 1263, 292]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v295 : PLift (checkEntries (2^7375) r295 = true) :=
  ⟨by decide +kernel⟩

def r296 : List ℕ := [848, 235, 815, 62, 1500, 119, 1140, 89, 279, 229, 0, 437, 1508, 150, 192, 711, 207, 438, 244, 938, 160, 522, 607, 863, 301]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v296 : PLift (checkEntries (2^7400) r296 = true) :=
  ⟨by decide +kernel⟩

def r297 : List ℕ := [711, 620, 751, 331, 0, 32, 1509, 1160, 760, 333, 1113, 217, 182, 470, 0, 155, 793, 1475, 0, 472, 1046, 0, 1067, 1954, 118]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v297 : PLift (checkEntries (2^7425) r297 = true) :=
  ⟨by decide +kernel⟩

def r298 : List ℕ := [1035, 17, 1350, 516, 0, 1555, 0, 2230, 317, 167, 1689, 732, 38, 2069, 126, 393, 419, 1694, 1026, 561, 935, 1959, 1380, 528, 369]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v298 : PLift (checkEntries (2^7450) r298 = true) :=
  ⟨by decide +kernel⟩

def r299 : List ℕ := [703, 1967, 650, 701, 1214, 126, 0, 1116, 322, 195, 709, 378, 1494, 2227, 1705, 17, 0, 944, 0, 1678, 0, 572, 1241, 1444, 1343]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v299 : PLift (checkEntries (2^7475) r299 = true) :=
  ⟨by decide +kernel⟩

def r300 : List ℕ := [1596, 1191, 684, 2133, 158, 1344, 370, 851, 434, 2150, 0, 1774, 104, 929, 79, 47, 1260, 1043, 44, 524, 1702, 0, 435, 1321, 71]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v300 : PLift (checkEntries (2^7500) r300 = true) :=
  ⟨by decide +kernel⟩

def r301 : List ℕ := [1289, 312, 0, 370, 774, 0, 169, 265, 400, 56, 1466, 312, 1200, 1696, 1205, 2, 1149, 901, 1000, 90, 718, 896, 23, 224, 1723]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v301 : PLift (checkEntries (2^7525) r301 = true) :=
  ⟨by decide +kernel⟩

def r302 : List ℕ := [1651, 0, 2107, 1064, 196, 0, 7, 0, 1883, 550, 270, 842, 809, 878, 1270, 1117, 483, 905, 0, 401, 998, 190, 20, 104, 468]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v302 : PLift (checkEntries (2^7550) r302 = true) :=
  ⟨by decide +kernel⟩

def r303 : List ℕ := [858, 0, 532, 946, 313, 147, 2047, 290, 540, 500, 172, 530, 207, 224, 33, 52, 140, 145, 490, 408, 405, 1511, 272, 839, 0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v303 : PLift (checkEntries (2^7575) r303 = true) :=
  ⟨by decide +kernel⟩

def r304 : List ℕ := [360, 2062, 1012, 1544, 431, 285, 1190, 1323, 717, 39, 629, 287, 708, 0, 922, 492, 1451, 0, 0, 164, 221, 493, 1197, 1032, 1007]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v304 : PLift (checkEntries (2^7600) r304 = true) :=
  ⟨by decide +kernel⟩

def r305 : List ℕ := [288, 15, 1077, 910, 292, 150, 931, 413, 209, 111, 0, 230, 1934, 0, 1631, 182, 495, 1137, 715, 1332, 481, 1669, 303, 176, 5]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v305 : PLift (checkEntries (2^7625) r305 = true) :=
  ⟨by decide +kernel⟩

def r306 : List ℕ := [191, 22, 107, 1466, 300, 1627, 2050, 0, 0, 47, 50, 1210, 970, 553, 1015, 606, 369, 310, 301, 0, 234, 44, 359, 204, 1934]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v306 : PLift (checkEntries (2^7650) r306 = true) :=
  ⟨by decide +kernel⟩

def r307 : List ℕ := [1899, 9, 131, 1858, 0, 0, 432, 768, 0, 143, 456, 924, 0, 1046, 753, 556, 0, 1009, 318, 208, 778, 17, 2162, 464, 320]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v307 : PLift (checkEntries (2^7675) r307 = true) :=
  ⟨by decide +kernel⟩

def r308 : List ℕ := [183, 1030, 115, 1481, 1651, 1025, 438, 238, 0, 888, 302, 652, 671, 306, 1611, 145, 1087, 1546, 2302, 278, 617, 1970, 1384, 860, 87]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v308 : PLift (checkEntries (2^7700) r308 = true) :=
  ⟨by decide +kernel⟩

def r309 : List ℕ := [0, 612, 388, 0, 862, 373, 2217, 110, 0, 1692, 0, 1821, 1974, 112, 0, 405, 1180, 0, 184, 1906, 119, 0, 304, 1876, 141]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v309 : PLift (checkEntries (2^7725) r309 = true) :=
  ⟨by decide +kernel⟩

def r310 : List ℕ := [1911, 2193, 2052, 87, 44, 950, 214, 40, 1759, 321, 689, 316, 0, 1143, 133, 740, 485, 416, 616, 28, 282, 223, 524, 188, 1735]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v310 : PLift (checkEntries (2^7750) r310 = true) :=
  ⟨by decide +kernel⟩

def r311 : List ℕ := [0, 52, 1223, 611, 1918, 2080, 1753, 1728, 178, 1441, 1376, 0, 991, 2023, 901, 1523, 361, 726, 545, 0, 187, 885, 363, 551, 146]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v311 : PLift (checkEntries (2^7775) r311 = true) :=
  ⟨by decide +kernel⟩

def r312 : List ℕ := [522, 797, 778, 68, 0, 0, 126, 1254, 0, 157, 431, 628, 1089, 1394, 243, 199, 922, 501, 759, 423, 295, 82, 0, 2291, 761]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v312 : PLift (checkEntries (2^7800) r312 = true) :=
  ⟨by decide +kernel⟩

def r313 : List ℕ := [310, 1439, 798, 1978, 378, 0, 1602, 766, 73, 342, 225, 202, 1115, 767, 1834, 735, 1849, 271, 664, 996, 541, 61, 257, 1285, 131]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v313 : PLift (checkEntries (2^7825) r313 = true) :=
  ⟨by decide +kernel⟩

def r314 : List ℕ := [471, 1966, 32, 1183, 308, 1033, 927, 0, 1267, 561, 1551, 431, 654, 381, 1269, 719, 741, 0, 1453, 364, 1467, 994, 263, 1267, 783]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v314 : PLift (checkEntries (2^7850) r314 = true) :=
  ⟨by decide +kernel⟩

def r315 : List ℕ := [1184, 227, 874, 454, 0, 865, 2197, 1595, 0, 27, 1343, 1330, 1633, 1585, 379, 0, 997, 1219, 197, 0, 971, 100, 649, 967, 1836]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v315 : PLift (checkEntries (2^7875) r315 = true) :=
  ⟨by decide +kernel⟩

def r316 : List ℕ := [896, 920, 711, 1284, 1764, 288, 333, 364, 968, 327, 572, 290, 1666, 1453, 969, 248, 0, 1027, 0, 0, 659, 56, 1735, 939, 1188]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v316 : PLift (checkEntries (2^7900) r316 = true) :=
  ⟨by decide +kernel⟩

def r317 : List ℕ := [106, 92, 1730, 1156, 0, 533, 796, 0, 475, 0, 525, 1736, 1509, 1257, 289, 348, 1206, 889, 845, 880, 442, 1220, 1899, 749, 51]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v317 : PLift (checkEntries (2^7925) r317 = true) :=
  ⟨by decide +kernel⟩

def r318 : List ℕ := [255, 0, 25, 2282, 1833, 611, 1695, 538, 331, 0, 1856, 242, 1436, 805, 1656, 1722, 1165, 244, 681, 1161, 1929, 1418, 68, 0, 1862]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v318 : PLift (checkEntries (2^7950) r318 = true) :=
  ⟨by decide +kernel⟩

def r319 : List ℕ := [2014, 1285, 0, 664, 808, 260, 692, 397, 1295, 0, 92, 908, 0, 857, 164, 155, 903, 571, 548, 670, 1900, 1512, 0, 0, 1084]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v319 : PLift (checkEntries (2^7975) r319 = true) :=
  ⟨by decide +kernel⟩

def r320 : List ℕ := [1148, 828, 1315, 41, 1994, 917, 188, 318, 204, 1880, 420, 958, 1148, 2079, 275, 1862, 422, 0, 1647, 1166, 271, 785, 853, 0, 184]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v320 : PLift (checkEntries (2^8000) r320 = true) :=
  ⟨by decide +kernel⟩

def r321 : List ℕ := [1304, 97, 427, 1025, 2215, 1121, 1219, 233, 378, 0, 1918, 365, 1946, 403, 421, 2, 1731, 1441, 1161, 564, 2210, 279, 601, 597, 446]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v321 : PLift (checkEntries (2^8025) r321 = true) :=
  ⟨by decide +kernel⟩

def r322 : List ℕ := [0, 470, 1978, 1058, 220, 0, 590, 1390, 197, 673, 1919, 312, 592, 669, 1361, 0, 76, 719, 341, 2068, 1256, 772, 1034, 1320, 343]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v322 : PLift (checkEntries (2^8050) r322 = true) :=
  ⟨by decide +kernel⟩

def r323 : List ℕ := [1047, 141, 264, 1355, 313, 991, 271, 780, 67, 101, 1223, 543, 79, 0, 695, 2186, 173, 5, 364, 1780, 1857, 787, 0, 1653, 1485]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v323 : PLift (checkEntries (2^8075) r323 = true) :=
  ⟨by decide +kernel⟩

def r324 : List ℕ := [0, 496, 260, 772, 1153, 566, 784, 1381, 17, 1291, 858, 1626, 1476, 1535, 155, 695, 959, 1120, 648, 626, 1332, 1360, 32, 1796, 2194]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v324 : PLift (checkEntries (2^8100) r324 = true) :=
  ⟨by decide +kernel⟩

def r325 : List ℕ := [2431, 1879, 1300, 1638, 627, 1206, 457, 891, 0, 1983, 28, 1468, 2075, 706, 581, 635, 0, 1420, 316, 2231, 382, 637, 1636, 1949, 528]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v325 : PLift (checkEntries (2^8125) r325 = true) :=
  ⟨by decide +kernel⟩

def r326 : List ℕ := [0, 384, 633, 22, 1441, 606, 1381, 386, 1463, 24, 0, 666, 1949, 617, 1111, 392, 1488, 16, 319, 808, 633, 363, 1164, 862, 451]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v326 : PLift (checkEntries (2^8150) r326 = true) :=
  ⟨by decide +kernel⟩

def r327 : List ℕ := [477, 966, 744, 1150, 1439, 300, 1131, 1292, 1805, 618, 646, 633, 533, 220, 258, 1602, 1385, 1197, 0, 584, 458, 2327, 1381, 726, 365]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v327 : PLift (checkEntries (2^8175) r327 = true) :=
  ⟨by decide +kernel⟩

def r328 : List ℕ := [572, 133, 302, 0, 82, 948, 934, 0, 76, 0, 1243, 134, 936, 149, 1108, 838, 100, 136, 1756, 335, 2275, 86, 1212, 1204, 310]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v328 : PLift (checkEntries (2^8200) r328 = true) :=
  ⟨by decide +kernel⟩

def r329 : List ℕ := [0, 630, 341, 1834, 0, 93, 425, 963, 1791, 523, 1548, 1609, 267, 289, 330, 794, 2365, 373, 539, 586, 1062, 595, 68, 565, 1277]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v329 : PLift (checkEntries (2^8225) r329 = true) :=
  ⟨by decide +kernel⟩

def r330 : List ℕ := [0, 558, 1907, 1734, 203, 632, 586, 0, 166, 1081, 0, 2092, 419, 23, 1444, 261, 450, 499, 234, 380, 434, 33, 1183, 175, 698]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v330 : PLift (checkEntries (2^8250) r330 = true) :=
  ⟨by decide +kernel⟩

def r331 : List ℕ := [266, 2146, 572, 15, 618, 195, 1165, 1845, 1488, 1268, 0, 134, 155, 1543, 1259, 132, 854, 78, 60, 2122, 1622, 0, 708, 28, 1320]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v331 : PLift (checkEntries (2^8275) r331 = true) :=
  ⟨by decide +kernel⟩

def r332 : List ℕ := [550, 1982, 108, 280, 35, 978, 1076, 343, 1231, 2160, 37, 138, 1380, 117, 19, 590, 183, 111, 452, 464, 633, 459, 0, 0, 1071]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v332 : PLift (checkEntries (2^8300) r332 = true) :=
  ⟨by decide +kernel⟩

def r333 : List ℕ := [1040, 172, 1995, 0, 433, 254, 218, 2258, 1159, 1223, 933, 0, 1929, 398, 177, 0, 2015, 42, 1340, 1002, 179, 2025, 1985, 0, 1842]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v333 : PLift (checkEntries (2^8325) r333 = true) :=
  ⟨by decide +kernel⟩

def r334 : List ℕ := [0, 0, 757, 2179, 316, 291, 742, 38, 0, 150, 0, 328, 1306, 51, 446, 676, 1611, 437, 1799, 1376, 786, 373, 307, 439, 312]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v334 : PLift (checkEntries (2^8350) r334 = true) :=
  ⟨by decide +kernel⟩

def r335 : List ℕ := [683, 578, 2419, 178, 1057, 93, 800, 1286, 201, 7, 0, 363, 601, 0, 786, 558, 792, 1132, 0, 1700, 1975, 763, 1452, 1341, 126]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v335 : PLift (checkEntries (2^8375) r335 = true) :=
  ⟨by decide +kernel⟩

def r336 : List ℕ := [9, 1095, 740, 0, 17, 128, 461, 23, 710, 0, 0, 0, 596, 647, 1108, 931, 0, 1696, 1970, 127, 1298, 635, 1982, 240, 0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v336 : PLift (checkEntries (2^8400) r336 = true) :=
  ⟨by decide +kernel⟩

def r337 : List ℕ := [227, 1499, 222, 712, 720, 0, 228, 57, 1058, 51, 630, 613, 627, 620, 1256, 0, 1992, 0, 129, 82, 0, 2174, 1266, 394, 130]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v337 : PLift (checkEntries (2^8425) r337 = true) :=
  ⟨by decide +kernel⟩

def r338 : List ℕ := [1005, 391, 759, 0, 261, 1162, 751, 115, 154, 427, 1353, 1112, 784, 26, 218, 429, 1332, 267, 1116, 1298, 535, 97, 1334, 940, 639]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v338 : PLift (checkEntries (2^8450) r338 = true) :=
  ⟨by decide +kernel⟩

def r339 : List ℕ := [261, 2144, 150, 1842, 292, 1002, 2387, 800, 405, 14, 542, 1677, 0, 528, 354, 936, 166, 1588, 0, 641, 1903, 188, 602, 1350, 623]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v339 : PLift (checkEntries (2^8475) r339 = true) :=
  ⟨by decide +kernel⟩

def r340 : List ℕ := [0, 1310, 305, 1018, 1470, 1968, 569, 1062, 0, 175, 2071, 692, 802, 505, 76, 956, 538, 114, 300, 507, 1478, 9, 465, 664, 302]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v340 : PLift (checkEntries (2^8500) r340 = true) :=
  ⟨by decide +kernel⟩

def r341 : List ℕ := [0, 325, 815, 267, 257, 484, 624, 244, 879, 268, 919, 1518, 1585, 224, 668, 2, 2354, 357, 1444, 257, 1052, 1808, 2427, 999, 2280]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v341 : PLift (checkEntries (2^8525) r341 = true) :=
  ⟨by decide +kernel⟩

def r342 : List ℕ := [2224, 1233, 500, 230, 1043, 441, 345, 0, 502, 0, 76, 0, 1842, 240, 368, 2254, 647, 0, 275, 0, 74, 464, 0, 958, 2414]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v342 : PLift (checkEntries (2^8550) r342 = true) :=
  ⟨by decide +kernel⟩

def r343 : List ℕ := [850, 2266, 163, 525, 51, 690, 67, 1628, 184, 527, 531, 50, 2083, 121, 678, 1142, 2103, 900, 233, 1243, 475, 2512, 930, 1375, 58]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v343 : PLift (checkEntries (2^8575) r343 = true) :=
  ⟨by decide +kernel⟩

def r344 : List ℕ := [2231, 0, 978, 466, 1750, 1607, 214, 1126, 884, 98, 0, 1040, 245, 383, 1472, 99, 71, 640, 0, 2105, 171, 12, 615, 587, 189]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v344 : PLift (checkEntries (2^8600) r344 = true) :=
  ⟨by decide +kernel⟩

def r345 : List ℕ := [1310, 1323, 888, 1062, 711, 752, 1564, 810, 364, 645, 172, 247, 780, 798, 0, 1246, 1082, 63, 1147, 0, 0, 1437, 0, 223, 0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v345 : PLift (checkEntries (2^8625) r345 = true) :=
  ⟨by decide +kernel⟩

def r346 : List ℕ := [144, 554, 497, 217, 0, 188, 328, 365, 0, 0, 788, 1805, 81, 636, 23, 664, 1104, 1771, 438, 138, 358, 120, 1958, 950, 775]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v346 : PLift (checkEntries (2^8650) r346 = true) :=
  ⟨by decide +kernel⟩

def r347 : List ℕ := [2208, 2097, 104, 0, 310, 1029, 685, 357, 2331, 0, 311, 1704, 868, 123, 316, 1110, 2132, 1706, 305, 1887, 2081, 53, 189, 1033, 1772]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v347 : PLift (checkEntries (2^8675) r347 = true) :=
  ⟨by decide +kernel⟩

def r348 : List ℕ := [172, 793, 1596, 2253, 270, 378, 786, 369, 1006, 95, 244, 1404, 2000, 2066, 753, 125, 83, 94, 72, 732, 856, 560, 30, 143, 1119]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v348 : PLift (checkEntries (2^8700) r348 = true) :=
  ⟨by decide +kernel⟩

def r349 : List ℕ := [710, 149, 1554, 670, 629, 18, 525, 151, 917, 607, 0, 246, 368, 584, 60, 609, 807, 653, 553, 592, 842, 45, 274, 137, 121]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v349 : PLift (checkEntries (2^8725) r349 = true) :=
  ⟨by decide +kernel⟩

def r350 : List ℕ := [354, 924, 47, 865, 413, 379, 546, 1600, 1737, 115, 415, 286, 766, 574, 1342, 1587, 1231, 1165, 513, 384, 134, 10, 0, 0, 2018]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v350 : PLift (checkEntries (2^8750) r350 = true) :=
  ⟨by decide +kernel⟩

def r351 : List ℕ := [2024, 357, 837, 1112, 1564, 1160, 295, 835, 435, 530, 1756, 0, 360, 1311, 596, 1592, 0, 43, 3, 132, 263, 741, 1916, 791, 1306]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v351 : PLift (checkEntries (2^8775) r351 = true) :=
  ⟨by decide +kernel⟩

def r352 : List ℕ := [134, 1233, 560, 68, 888, 372, 135, 343, 854, 1488, 529, 0, 752, 1068, 120, 323, 700, 0, 1535, 0, 622, 440, 809, 217, 497]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v352 : PLift (checkEntries (2^8800) r352 = true) :=
  ⟨by decide +kernel⟩

def r353 : List ℕ := [2582, 2296, 1112, 658, 63, 1727, 873, 126, 739, 1116, 518, 582, 0, 57, 1202, 1424, 400, 753, 392, 1436, 1145, 705, 1595, 582, 1262]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v353 : PLift (checkEntries (2^8825) r353 = true) :=
  ⟨by decide +kernel⟩

def r354 : List ℕ := [165, 1147, 1334, 62, 921, 630, 198, 1694, 1016, 0, 1591, 0, 127, 896, 0, 35, 511, 167, 1227, 1273, 989, 1049, 195, 0, 181]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v354 : PLift (checkEntries (2^8850) r354 = true) :=
  ⟨by decide +kernel⟩

def r355 : List ℕ := [1274, 1955, 127, 837, 4, 182, 835, 1756, 100, 0, 6, 1823, 912, 798, 130, 1303, 215, 2341, 118, 2624, 461, 330, 0, 2646, 1446]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v355 : PLift (checkEntries (2^8875) r355 = true) :=
  ⟨by decide +kernel⟩

def r356 : List ℕ := [2510, 541, 353, 280, 123, 366, 1510, 1207, 740, 532, 225, 1249, 994, 145, 808, 0, 1628, 648, 401, 1673, 920, 542, 1500, 232, 1524]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v356 : PLift (checkEntries (2^8900) r356 = true) :=
  ⟨by decide +kernel⟩

def r357 : List ℕ := [2324, 539, 544, 635, 407, 32, 1832, 1429, 546, 127, 492, 34, 2009, 1095, 185, 240, 1796, 0, 1519, 59, 113, 1269, 199, 189, 255]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v357 : PLift (checkEntries (2^8925) r357 = true) :=
  ⟨by decide +kernel⟩

def r358 : List ℕ := [2076, 1086, 0, 588, 4, 517, 2084, 0, 19, 1152, 1877, 392, 2028, 160, 145, 183, 977, 486, 320, 162, 114, 209, 273, 0, 220]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v358 : PLift (checkEntries (2^8950) r358 = true) :=
  ⟨by decide +kernel⟩

def r359 : List ℕ := [0, 532, 657, 743, 1961, 2049, 931, 0, 2225, 1047, 1440, 0, 2286, 522, 664, 1357, 7, 158, 2135, 0, 2665, 185, 411, 72, 1066]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v359 : PLift (checkEntries (2^8975) r359 = true) :=
  ⟨by decide +kernel⟩

def r360 : List ℕ := [124, 44, 2284, 79, 1245, 2303, 2010, 675, 1810, 443, 2643, 0, 1065, 1244, 5, 518, 534, 382, 362, 47, 43, 1021, 849, 129, 1985]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v360 : PLift (checkEntries (2^9000) r360 = true) :=
  ⟨by decide +kernel⟩

def r361 : List ℕ := [687, 465, 1752, 405, 528, 715, 11, 137, 130, 1464, 85, 122, 1953, 287, 215, 2, 1480, 75, 772, 289, 739, 457, 743, 1766, 581]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v361 : PLift (checkEntries (2^9025) r361 = true) :=
  ⟨by decide +kernel⟩

def r362 : List ℕ := [291, 735, 361, 559, 122, 177, 2003, 2267, 585, 1476, 395, 330, 931, 608, 278, 383, 350, 375, 274, 2011, 1642, 357, 2128, 2519, 2030]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v362 : PLift (checkEntries (2^9050) r362 = true) :=
  ⟨by decide +kernel⟩

def r363 : List ℕ := [1277, 806, 1291, 54, 77, 262, 132, 1777, 1293, 1252, 0, 1488, 58, 1110, 467, 718, 1825, 0, 191, 303, 1022, 1277, 575, 0, 0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v363 : PLift (checkEntries (2^9075) r363 = true) :=
  ⟨by decide +kernel⟩

def r364 : List ℕ := [85, 937, 2692, 325, 395, 607, 1009, 820, 490, 1815, 2329, 23, 692, 94, 167, 59, 865, 380, 2195, 2736, 722, 799, 1485, 98, 208]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v364 : PLift (checkEntries (2^9100) r364 = true) :=
  ⟨by decide +kernel⟩

def r365 : List ℕ := [822, 359, 2070, 1080, 1745, 0, 46, 524, 7, 1463, 76, 828, 12, 667, 749, 75, 874, 46, 29, 768, 1149, 748, 822, 113, 0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v365 : PLift (checkEntries (2^9125) r365 = true) :=
  ⟨by decide +kernel⟩

def r366 : List ℕ := [1338, 1916, 0, 354, 1694, 906, 149, 2554, 20, 605, 2086, 207, 1584, 137, 315, 213, 1367, 657, 2672, 198, 317, 314, 509, 916, 793]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v366 : PLift (checkEntries (2^9150) r366 = true) :=
  ⟨by decide +kernel⟩

def r367 : List ℕ := [249, 161, 243, 404, 0, 795, 973, 38, 479, 82, 394, 796, 369, 2506, 109, 1019, 838, 902, 1884, 1814, 742, 2270, 585, 1545, 536]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v367 : PLift (checkEntries (2^9175) r367 = true) :=
  ⟨by decide +kernel⟩

def r368 : List ℕ := [0, 705, 291, 1056, 453, 0, 2277, 1206, 196, 126, 1104, 651, 1536, 0, 777, 0, 0, 620, 1092, 1183, 2477, 934, 1301, 638, 2065]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v368 : PLift (checkEntries (2^9200) r368 = true) :=
  ⟨by decide +kernel⟩

def r369 : List ℕ := [1230, 942, 363, 0, 1514, 1147, 38, 1890, 1271, 213, 856, 244, 0, 156, 60, 792, 1018, 153, 896, 0, 62, 969, 1016, 100, 83]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v369 : PLift (checkEntries (2^9225) r369 = true) :=
  ⟨by decide +kernel⟩

def r370 : List ℕ := [448, 421, 2232, 2053, 1303, 839, 2253, 2575, 197, 74, 887, 1228, 1385, 495, 1334, 546, 579, 221, 262, 244, 503, 1889, 1251, 1510, 670]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v370 : PLift (checkEntries (2^9250) r370 = true) :=
  ⟨by decide +kernel⟩

def r371 : List ℕ := [254, 164, 187, 1014, 2439, 0, 1027, 2481, 1902, 24, 57, 1189, 1241, 383, 751, 1088, 931, 1106, 1520, 694, 617, 0, 680, 543, 201]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v371 : PLift (checkEntries (2^9275) r371 = true) :=
  ⟨by decide +kernel⟩

def r372 : List ℕ := [1637, 0, 965, 141, 59, 1166, 940, 1789, 1316, 195, 398, 1693, 1633, 723, 2033, 660, 2604, 622, 314, 15, 1368, 644, 1067, 2521, 67]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v372 : PLift (checkEntries (2^9300) r372 = true) :=
  ⟨by decide +kernel⟩

def r373 : List ℕ := [403, 94, 1576, 958, 344, 2623, 379, 1330, 126, 714, 550, 2268, 1305, 269, 1959, 70, 171, 74, 428, 2190, 787, 150, 674, 426, 41]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v373 : PLift (checkEntries (2^9325) r373 = true) :=
  ⟨by decide +kernel⟩

def r374 : List ℕ := [998, 719, 310, 1158, 2180, 146, 558, 0, 1799, 0, 209, 728, 397, 282, 1428, 562, 2194, 16, 667, 608, 561, 511, 1750, 35, 288]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v374 : PLift (checkEntries (2^9350) r374 = true) :=
  ⟨by decide +kernel⟩

def r375 : List ℕ := [330, 647, 22, 594, 134, 290, 2143, 527, 1893, 0, 1332, 395, 1960, 2733, 1163, 947, 0, 2777, 754, 895, 417, 0, 646, 0, 547]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v375 : PLift (checkEntries (2^9375) r375 = true) :=
  ⟨by decide +kernel⟩

def r376 : List ℕ := [1265, 747, 329, 471, 653, 1688, 0, 256, 699, 1925, 2140, 899, 913, 277, 0, 2551, 1367, 986, 313, 1221, 71, 2050, 857, 988, 35]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v376 : PLift (checkEntries (2^9400) r376 = true) :=
  ⟨by decide +kernel⟩

def r377 : List ℕ := [657, 792, 995, 871, 500, 738, 201, 716, 146, 1324, 2274, 1517, 290, 546, 1120, 1325, 328, 489, 904, 94, 182, 284, 1002, 1096, 498]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v377 : PLift (checkEntries (2^9425) r377 = true) :=
  ⟨by decide +kernel⟩

def r378 : List ℕ := [0, 1392, 193, 575, 24, 70, 0, 176, 82, 2170, 0, 0, 524, 257, 0, 770, 1167, 1079, 37, 553, 2817, 11, 337, 671, 0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v378 : PLift (checkEntries (2^9450) r378 = true) :=
  ⟨by decide +kernel⟩

def r379 : List ℕ := [1896, 1376, 1709, 466, 542, 292, 2425, 128, 1860, 280, 644, 590, 1836, 1547, 900, 0, 2803, 1410, 306, 1124, 1679, 780, 2161, 1336, 331]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v379 : PLift (checkEntries (2^9475) r379 = true) :=
  ⟨by decide +kernel⟩

def r380 : List ℕ := [659, 788, 489, 876, 169, 223, 105, 0, 0, 99, 689, 278, 120, 2025, 1218, 24, 97, 1209, 2669, 587, 1594, 676, 922, 1429, 346]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v380 : PLift (checkEntries (2^9500) r380 = true) :=
  ⟨by decide +kernel⟩

def r381 : List ℕ := [238, 0, 3, 1349, 284, 1498, 509, 2313, 557, 7, 155, 301, 124, 837, 1322, 2, 607, 1707, 2774, 1273, 521, 1105, 1392, 573, 2609]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v381 : PLift (checkEntries (2^9525) r381 = true) :=
  ⟨by decide +kernel⟩

def r382 : List ℕ := [6, 123, 659, 488, 1179, 437, 495, 1399, 0, 1033, 0, 410, 1329, 775, 2246, 14, 2677, 1724, 143, 48, 37, 445, 1504, 1517, 1075]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v382 : PLift (checkEntries (2^9550) r382 = true) :=
  ⟨by decide +kernel⟩

def r383 : List ℕ := [367, 1738, 488, 444, 90, 699, 153, 161, 1262, 1131, 130, 0, 109, 0, 1918, 607, 1891, 171, 1872, 330, 56, 1527, 490, 217, 296]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v383 : PLift (checkEntries (2^9575) r383 = true) :=
  ⟨by decide +kernel⟩

def r384 : List ℕ := [638, 1041, 354, 492, 863, 875, 24, 911, 774, 463, 244, 2134, 0, 820, 1591, 313, 147, 0, 576, 1085, 584, 1054, 834, 290, 867]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v384 : PLift (checkEntries (2^9600) r384 = true) :=
  ⟨by decide +kernel⟩

def r385 : List ℕ := [109, 1092, 171, 216, 90, 676, 739, 184, 2061, 218, 393, 8, 2303, 0, 365, 553, 2857, 1087, 2220, 266, 1096, 1862, 52, 1847, 1054]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v385 : PLift (checkEntries (2^9625) r385 = true) :=
  ⟨by decide +kernel⟩

def r386 : List ℕ := [43, 482, 769, 410, 176, 62, 2305, 665, 1363, 49, 106, 1341, 610, 185, 708, 271, 457, 2623, 1013, 440, 1193, 902, 408, 39, 674]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v386 : PLift (checkEntries (2^9650) r386 = true) :=
  ⟨by decide +kernel⟩

def r387 : List ℕ := [706, 2277, 642, 434, 867, 928, 923, 480, 4, 436, 1859, 71, 33, 1151, 819, 1136, 229, 1018, 2237, 973, 660, 1529, 409, 1833, 165]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v387 : PLift (checkEntries (2^9675) r387 = true) :=
  ⟨by decide +kernel⟩

def r388 : List ℕ := [782, 507, 335, 338, 925, 1006, 784, 0, 1753, 1107, 171, 518, 1412, 298, 50, 2910, 803, 596, 1082, 299, 1594, 660, 455, 2450, 97]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v388 : PLift (checkEntries (2^9700) r388 = true) :=
  ⟨by decide +kernel⟩

def r389 : List ℕ := [1770, 1644, 478, 2811, 1009, 694, 1019, 1706, 1516, 471, 1246, 0, 0, 1867, 230, 2493, 587, 62, 1604, 0, 2058, 426, 1288, 255, 271]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v389 : PLift (checkEntries (2^9725) r389 = true) :=
  ⟨by decide +kernel⟩

def r390 : List ℕ := [938, 518, 640, 1196, 2619, 677, 1106, 607, 569, 22, 0, 844, 1437, 142, 384, 0, 2557, 0, 528, 1445, 689, 2878, 2367, 303, 1939]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v390 : PLift (checkEntries (2^9750) r390 = true) :=
  ⟨by decide +kernel⟩

def r391 : List ℕ := [1949, 22, 35, 0, 305, 504, 0, 834, 1669, 549, 2188, 873, 736, 200, 56, 1187, 66, 835, 105, 1450, 0, 584, 897, 1230, 32]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v391 : PLift (checkEntries (2^9775) r391 = true) :=
  ⟨by decide +kernel⟩

def r392 : List ℕ := [1197, 25, 668, 539, 924, 1167, 516, 30, 237, 1203, 327, 15, 2079, 706, 713, 445, 543, 614, 669, 49, 337, 168, 544, 1266, 590]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v392 : PLift (checkEntries (2^9800) r392 = true) :=
  ⟨by decide +kernel⟩

def r393 : List ℕ := [114, 205, 741, 1362, 0, 932, 431, 1791, 1326, 148, 585, 1549, 1991, 1851, 670, 444, 1987, 2110, 67, 5, 672, 501, 1338, 2001, 483]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v393 : PLift (checkEntries (2^9825) r393 = true) :=
  ⟨by decide +kernel⟩

def r394 : List ℕ := [191, 2799, 1461, 297, 471, 801, 192, 1830, 52, 299, 790, 352, 0, 1347, 1692, 1736, 684, 61, 1852, 624, 2396, 1086, 1589, 2300, 771]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v394 : PLift (checkEntries (2^9850) r394 = true) :=
  ⟨by decide +kernel⟩

def r395 : List ℕ := [2005, 2398, 155, 1075, 0, 1605, 788, 1814, 100, 799, 200, 730, 271, 618, 2371, 452, 2200, 746, 777, 2463, 142, 2629, 14, 446, 614]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v395 : PLift (checkEntries (2^9875) r395 = true) :=
  ⟨by decide +kernel⟩

def r396 : List ℕ := [244, 2885, 2418, 516, 1269, 2055, 636, 1376, 929, 121, 2025, 686, 432, 0, 205, 1801, 1859, 67, 1465, 117, 42, 35, 537, 79, 193]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v396 : PLift (checkEntries (2^9900) r396 = true) :=
  ⟨by decide +kernel⟩

def r397 : List ℕ := [783, 1981, 477, 521, 355, 606, 0, 2920, 0, 54, 2537, 636, 1383, 126, 1119, 250, 500, 101, 18, 174, 42, 1012, 2319, 1173, 824]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v397 : PLift (checkEntries (2^9925) r397 = true) :=
  ⟨by decide +kernel⟩

def r398 : List ℕ := [2054, 1996, 160, 0, 0, 383, 111, 942, 2188, 1146, 311, 2349, 59, 823, 133, 1624, 394, 1140, 255, 208, 44, 2530, 2044, 60, 257]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v398 : PLift (checkEntries (2^9950) r398 = true) :=
  ⟨by decide +kernel⟩

def r399 : List ℕ := [313, 46, 409, 2046, 851, 710, 2480, 0, 307, 237, 545, 941, 1841, 720, 495, 585, 157, 2303, 135, 972, 102, 415, 822, 529, 804]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v399 : PLift (checkEntries (2^9975) r399 = true) :=
  ⟨by decide +kernel⟩

def r400 : List ℕ := [784, 0, 690, 95, 2140, 15, 2921, 670, 415, 495, 2084, 1583, 168, 141, 308, 32, 560, 14, 368, 816, 2227, 522, 2020, 828, 415]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v400 : PLift (checkEntries (2^10000) r400 = true) :=
  ⟨by decide +kernel⟩

def r401 : List ℕ := [65, 0, 147, 1924, 1360, 0, 1846, 0, 2112, 2023, 0, 844, 56, 900, 213, 2, 1579, 1369, 62, 611, 349, 241, 150, 544, 863]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v401 : PLift (checkEntries (2^10025) r401 = true) :=
  ⟨by decide +kernel⟩

def r402 : List ℕ := [551, 126, 965, 1381, 1470, 2121, 329, 292, 258, 837, 1614, 188, 91, 62, 38, 170, 1187, 0, 244, 2433, 71, 690, 288, 1381, 266]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v402 : PLift (checkEntries (2^10050) r402 = true) :=
  ⟨by decide +kernel⟩

def r403 : List ℕ := [551, 926, 660, 675, 309, 750, 161, 830, 407, 597, 420, 1305, 821, 448, 92, 157, 687, 1361, 1230, 685, 0, 51, 1082, 263, 237]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v403 : PLift (checkEntries (2^10075) r403 = true) :=
  ⟨by decide +kernel⟩

def r404 : List ℕ := [2595, 562, 1768, 376, 735, 1955, 591, 247, 2468, 2651, 661, 618, 143, 249, 747, 150, 797, 766, 0, 1579, 927, 2455, 20, 91, 1573]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v404 : PLift (checkEntries (2^10100) r404 = true) :=
  ⟨by decide +kernel⟩

def r405 : List ℕ := [268, 2479, 19, 600, 429, 1759, 186, 98, 224, 471, 2328, 527, 1990, 100, 393, 606, 112, 0, 513, 1006, 90, 348, 669, 914, 402]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v405 : PLift (checkEntries (2^10125) r405 = true) :=
  ⟨by decide +kernel⟩

def r406 : List ℕ := [1041, 287, 849, 780, 836, 1479, 1742, 289, 1717, 1823, 1535, 2667, 2895, 1853, 863, 1540, 1211, 448, 610, 432, 1074, 343, 1516, 938, 612]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v406 : PLift (checkEntries (2^10150) r406 = true) :=
  ⟨by decide +kernel⟩

def r407 : List ℕ := [374, 627, 2215, 551, 64, 461, 1460, 57, 1807, 24, 2455, 908, 575, 293, 0, 306, 114, 932, 916, 1467, 216, 644, 105, 53, 0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v407 : PLift (checkEntries (2^10175) r407 = true) :=
  ⟨by decide +kernel⟩

def r408 : List ℕ := [432, 1348, 853, 1623, 423, 470, 483, 1495, 819, 1208, 755, 660, 857, 95, 0, 265, 119, 0, 299, 2170, 1341, 342, 387, 917, 1484]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v408 : PLift (checkEntries (2^10200) r408 = true) :=
  ⟨by decide +kernel⟩

def r409 : List ℕ := [564, 1104, 339, 469, 474, 0, 1836, 650, 1544, 683, 1028, 1993, 4, 103, 789, 352, 78, 0, 1022, 1848, 1520, 244, 57, 10, 2307]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v409 : PLift (checkEntries (2^10225) r409 = true) :=
  ⟨by decide +kernel⟩

def r410 : List ℕ := [159, 486, 53, 539, 2041, 1083, 824, 1101, 2570, 636, 2383, 1540, 1266, 283, 2660, 263, 1714, 398, 4, 1016, 1809, 457, 1886, 1142, 790]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v410 : PLift (checkEntries (2^10250) r410 = true) :=
  ⟨by decide +kernel⟩

def r411 : List ℕ := [585, 1224, 1650, 503, 290, 133, 211, 1763, 1342, 504, 292, 450, 2250, 282, 243, 671, 2198, 1515, 0, 2943, 425, 1356, 820, 401, 107]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v411 : PLift (checkEntries (2^10275) r411 = true) :=
  ⟨by decide +kernel⟩

def r412 : List ℕ := [1074, 1736, 1026, 2445, 2050, 1155, 1193, 1168, 1070, 316, 1798, 126, 1536, 794, 1021, 509, 512, 144, 1044, 1282, 690, 0, 289, 631, 1505]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v412 : PLift (checkEntries (2^10300) r412 = true) :=
  ⟨by decide +kernel⟩

def r413 : List ℕ := [616, 127, 2213, 43, 1049, 586, 143, 129, 462, 232, 0, 549, 145, 1519, 519, 865, 781, 2306, 948, 478, 675, 2192, 371, 128, 729]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v413 : PLift (checkEntries (2^10325) r413 = true) :=
  ⟨by decide +kernel⟩

def r414 : List ℕ := [90, 243, 989, 2121, 658, 2601, 1202, 188, 1498, 439, 751, 101, 385, 2654, 2073, 407, 165, 741, 184, 1933, 326, 669, 775, 723, 231]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v414 : PLift (checkEntries (2^10350) r414 = true) :=
  ⟨by decide +kernel⟩

def r415 : List ℕ := [575, 348, 835, 1072, 1597, 377, 12, 701, 528, 371, 0, 985, 2555, 913, 0, 615, 712, 0, 1529, 326, 990, 903, 2848, 1362, 172]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v415 : PLift (checkEntries (2^10375) r415 = true) :=
  ⟨by decide +kernel⟩

def r416 : List ℕ := [665, 539, 654, 52, 439, 697, 2367, 1391, 512, 798, 892, 716, 328, 898, 1647, 203, 715, 228, 390, 2349, 725, 924, 138, 769, 723]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v416 : PLift (checkEntries (2^10400) r416 = true) :=
  ⟨by decide +kernel⟩

def r417 : List ℕ := [2027, 2645, 1234, 557, 239, 320, 2024, 97, 636, 1851, 1088, 0, 543, 2203, 78, 938, 0, 433, 1216, 261, 614, 0, 2096, 2985, 1217]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v417 : PLift (checkEntries (2^10425) r417 = true) :=
  ⟨by decide +kernel⟩

def r418 : List ℕ := [35, 266, 1616, 0, 6, 1377, 441, 357, 1201, 95, 738, 524, 574, 1393, 75, 2012, 43, 1136, 1283, 121, 926, 226, 1759, 0, 670]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v418 : PLift (checkEntries (2^10450) r418 = true) :=
  ⟨by decide +kernel⟩

def r419 : List ℕ := [580, 342, 1522, 396, 1782, 1246, 468, 107, 89, 1036, 1261, 2459, 1113, 128, 2778, 61, 2231, 1444, 631, 735, 31, 0, 22, 766, 1229]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v419 : PLift (checkEntries (2^10475) r419 = true) :=
  ⟨by decide +kernel⟩

def r420 : List ℕ := [442, 1084, 486, 325, 1107, 380, 976, 730, 550, 491, 974, 337, 174, 282, 1255, 414, 26, 682, 368, 573, 270, 778, 361, 365, 1327]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v420 : PLift (checkEntries (2^10500) r420 = true) :=
  ⟨by decide +kernel⟩

def r421 : List ℕ := [1229, 353, 1352, 0, 1271, 98, 341, 937, 622, 993, 1118, 1087, 584, 2636, 1560, 2, 0, 829, 858, 437, 79, 11, 1736, 274, 809]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v421 : PLift (checkEntries (2^10525) r421 = true) :=
  ⟨by decide +kernel⟩

def r422 : List ℕ := [1725, 771, 13, 574, 256, 706, 2020, 965, 0, 0, 2006, 2703, 1463, 967, 395, 332, 0, 246, 767, 85, 959, 2272, 2803, 2113, 1211]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v422 : PLift (checkEntries (2^10550) r422 = true) :=
  ⟨by decide +kernel⟩

def r423 : List ℕ := [652, 2524, 832, 2744, 1381, 353, 671, 476, 500, 1236, 2437, 934, 28, 547, 1969, 0, 777, 2533, 789, 664, 1308, 113, 2376, 2814, 865]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v423 : PLift (checkEntries (2^10575) r423 = true) :=
  ⟨by decide +kernel⟩

def r424 : List ℕ := [822, 668, 981, 533, 2941, 803, 67, 895, 1917, 470, 0, 908, 1191, 319, 115, 801, 112, 669, 28, 250, 440, 541, 11, 280, 1318]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v424 : PLift (checkEntries (2^10600) r424 = true) :=
  ⟨by decide +kernel⟩

def r425 : List ℕ := [915, 214, 1020, 576, 170, 1692, 1582, 559, 1563, 943, 1828, 2053, 592, 772, 429, 393, 1345, 354, 360, 1773, 1288, 681, 911, 687, 1098]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v425 : PLift (checkEntries (2^10625) r425 = true) :=
  ⟨by decide +kernel⟩

def r426 : List ℕ := [957, 636, 697, 1558, 1822, 666, 832, 713, 1359, 2207, 452, 1065, 13, 27, 1361, 0, 877, 367, 0, 2970, 208, 1164, 1792, 774, 230]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v426 : PLift (checkEntries (2^10650) r426 = true) :=
  ⟨by decide +kernel⟩

def r427 : List ℕ := [2270, 0, 0, 2325, 117, 815, 542, 12, 2255, 772, 345, 863, 1780, 2151, 132, 962, 11, 445, 239, 438, 1283, 170, 735, 595, 1417]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v427 : PLift (checkEntries (2^10675) r427 = true) :=
  ⟨by decide +kernel⟩

def r428 : List ℕ := [960, 967, 2158, 1874, 65, 749, 207, 482, 1213, 718, 67, 2085, 449, 543, 1466, 487, 2862, 462, 339, 2473, 101, 2564, 521, 1257, 257]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v428 : PLift (checkEntries (2^10700) r428 = true) :=
  ⟨by decide +kernel⟩

def r429 : List ℕ := [1056, 546, 846, 1438, 416, 2737, 1612, 584, 36, 2364, 59, 132, 2861, 1175, 1040, 227, 947, 786, 220, 18, 409, 562, 2615, 1641, 2085]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v429 : PLift (checkEntries (2^10725) r429 = true) :=
  ⟨by decide +kernel⟩

def r430 : List ℕ := [318, 9, 525, 1387, 389, 175, 377, 245, 799, 912, 712, 876, 0, 2336, 543, 578, 19, 65, 472, 48, 697, 528, 939, 171, 1439]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v430 : PLift (checkEntries (2^10750) r430 = true) :=
  ⟨by decide +kernel⟩

def r431 : List ℕ := [768, 452, 1000, 1045, 795, 1535, 2113, 283, 2018, 3009, 1061, 456, 503, 259, 783, 1792, 440, 410, 79, 1228, 685, 1252, 2780, 220, 0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v431 : PLift (checkEntries (2^10775) r431 = true) :=
  ⟨by decide +kernel⟩

def r432 : List ℕ := [1221, 653, 1410, 361, 221, 522, 418, 285, 1427, 683, 1504, 986, 319, 946, 309, 298, 490, 988, 2676, 0, 1164, 1648, 1134, 965, 727]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v432 : PLift (checkEntries (2^10800) r432 = true) :=
  ⟨by decide +kernel⟩

def r433 : List ℕ := [1591, 1166, 0, 1337, 623, 38, 392, 1989, 98, 1327, 407, 353, 997, 426, 23, 768, 181, 370, 439, 1271, 0, 195, 2199, 774, 223]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v433 : PLift (checkEntries (2^10825) r433 = true) :=
  ⟨by decide +kernel⟩

def r434 : List ℕ := [139, 0, 1122, 794, 538, 37, 1600, 2016, 629, 2704, 2272, 314, 470, 730, 1171, 2237, 23, 2143, 835, 1141, 1689, 874, 25, 414, 1664]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v434 : PLift (checkEntries (2^10850) r434 = true) :=
  ⟨by decide +kernel⟩

def r435 : List ℕ := [0, 426, 335, 281, 0, 631, 443, 795, 912, 1327, 333, 928, 1176, 0, 568, 1078, 744, 1772, 594, 1646, 437, 2070, 111, 430, 674]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v435 : PLift (checkEntries (2^10875) r435 = true) :=
  ⟨by decide +kernel⟩

def r436 : List ℕ := [2569, 2746, 38, 1800, 307, 280, 1216, 110, 0, 532, 1057, 2259, 1029, 0, 2784, 1849, 566, 317, 3151, 1312, 101, 822, 578, 1122, 587]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v436 : PLift (checkEntries (2^10900) r436 = true) :=
  ⟨by decide +kernel⟩

def r437 : List ℕ := [329, 2015, 928, 1533, 1509, 680, 1354, 407, 172, 2215, 1675, 1500, 1548, 1732, 461, 1714, 141, 1807, 1719, 688, 280, 1297, 248, 710, 1825]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v437 : PLift (checkEntries (2^10925) r437 = true) :=
  ⟨by decide +kernel⟩

def r438 : List ℕ := [253, 504, 1782, 1281, 638, 1466, 780, 148, 12, 2681, 0, 2005, 326, 233, 0, 203, 1129, 1248, 646, 3275, 1303, 205, 2087, 944, 156]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v438 : PLift (checkEntries (2^10950) r438 = true) :=
  ⟨by decide +kernel⟩

def r439 : List ℕ := [0, 0, 63, 331, 2399, 1758, 115, 610, 1130, 1283, 0, 673, 455, 616, 1395, 220, 328, 2744, 1833, 1951, 556, 1922, 503, 94, 1589]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v439 : PLift (checkEntries (2^10975) r439 = true) :=
  ⟨by decide +kernel⟩

def r440 : List ℕ := [3039, 420, 1720, 685, 3145, 284, 395, 171, 205, 0, 387, 285, 1012, 120, 1189, 483, 3263, 0, 998, 2841, 596, 400, 1569, 3086, 624]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v440 : PLift (checkEntries (2^11000) r440 = true) :=
  ⟨by decide +kernel⟩

def r441 : List ℕ := [455, 1375, 161, 1886, 326, 2361, 523, 1530, 244, 0, 1713, 2015, 1676, 672, 1901, 2, 34, 912, 82, 97, 298, 2159, 679, 2240, 84]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v441 : PLift (checkEntries (2^11025) r441 = true) :=
  ⟨by decide +kernel⟩

def r442 : List ℕ := [236, 850, 1883, 472, 121, 937, 1296, 1027, 320, 1712, 1235, 522, 304, 171, 0, 710, 1164, 245, 459, 897, 672, 7, 2627, 591, 1401]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v442 : PLift (checkEntries (2^11050) r442 = true) :=
  ⟨by decide +kernel⟩

def r443 : List ℕ := [3213, 1115, 151, 374, 638, 2966, 1428, 78, 1748, 496, 122, 711, 282, 131, 1970, 480, 710, 379, 908, 431, 1972, 482, 1217, 785, 141]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v443 : PLift (checkEntries (2^11075) r443 = true) :=
  ⟨by decide +kernel⟩

def r444 : List ℕ := [433, 1163, 2096, 500, 2655, 923, 1113, 548, 584, 408, 2114, 0, 110, 1463, 579, 1899, 589, 651, 688, 906, 2144, 723, 1052, 2473, 889]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v444 : PLift (checkEntries (2^11100) r444 = true) :=
  ⟨by decide +kernel⟩

def r445 : List ℕ := [265, 2368, 531, 1768, 1463, 442, 266, 1355, 244, 1069, 514, 1287, 361, 1643, 851, 1993, 1815, 571, 797, 87, 723, 2419, 437, 1471, 2836]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v445 : PLift (checkEntries (2^11125) r445 = true) :=
  ⟨by decide +kernel⟩

def r446 : List ℕ := [328, 2691, 164, 379, 176, 487, 253, 582, 444, 1124, 361, 924, 142, 555, 3250, 600, 1006, 311, 1333, 2887, 1025, 2257, 788, 381, 2653]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v446 : PLift (checkEntries (2^11150) r446 = true) :=
  ⟨by decide +kernel⟩

def r447 : List ℕ := [634, 1896, 263, 805, 149, 2081, 2324, 2219, 1303, 1482, 0, 501, 458, 430, 373, 3263, 242, 414, 1297, 1362, 544, 285, 928, 1828, 338]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v447 : PLift (checkEntries (2^11175) r447 = true) :=
  ⟨by decide +kernel⟩

def r448 : List ℕ := [1183, 525, 71, 2046, 170, 824, 3208, 477, 997, 1408, 840, 241, 2194, 247, 1063, 1279, 359, 1034, 34, 685, 222, 459, 329, 723, 36]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v448 : PLift (checkEntries (2^11200) r448 = true) :=
  ⟨by decide +kernel⟩

def r449 : List ℕ := [306, 334, 2831, 0, 17, 38, 341, 506, 910, 2747, 826, 1045, 244, 805, 1644, 1960, 642, 168, 1377, 2108, 946, 401, 279, 994, 377]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v449 : PLift (checkEntries (2^11225) r449 = true) :=
  ⟨by decide +kernel⟩

def r450 : List ℕ := [1530, 33, 2505, 210, 1750, 2663, 1063, 1571, 1918, 206, 411, 1994, 1472, 176, 604, 1896, 39, 43, 1547, 0, 1408, 1898, 76, 2083, 1066]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v450 : PLift (checkEntries (2^11250) r450 = true) :=
  ⟨by decide +kernel⟩

def r451 : List ℕ := [198, 1114, 2140, 1355, 429, 3125, 0, 514, 604, 568, 529, 763, 251, 244, 606, 713, 84, 503, 3, 246, 66, 1132, 86, 657, 839]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v451 : PLift (checkEntries (2^11275) r451 = true) :=
  ⟨by decide +kernel⟩

def r452 : List ℕ := [1729, 934, 1959, 480, 1335, 412, 0, 337, 315, 68, 255, 383, 0, 237, 747, 157, 257, 1242, 1730, 1112, 557, 110, 371, 465, 55]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v452 : PLift (checkEntries (2^11300) r452 = true) :=
  ⟨by decide +kernel⟩

def r453 : List ℕ := [567, 404, 293, 114, 414, 1232, 197, 522, 2721, 1599, 934, 3068, 660, 0, 1746, 1477, 2465, 496, 1260, 255, 2214, 655, 715, 1241, 351]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v453 : PLift (checkEntries (2^11325) r453 = true) :=
  ⟨by decide +kernel⟩

def r454 : List ℕ := [256, 1842, 461, 495, 919, 947, 2536, 1398, 2437, 105, 1297, 238, 1128, 0, 1093, 121, 1298, 240, 0, 1303, 919, 1892, 694, 15, 2401]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v454 : PLift (checkEntries (2^11350) r454 = true) :=
  ⟨by decide +kernel⟩

def r455 : List ℕ := [1020, 1834, 0, 179, 17, 74, 1718, 1149, 119, 548, 18, 292, 2245, 917, 121, 2638, 758, 1111, 341, 241, 2567, 397, 264, 360, 2769]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v455 : PLift (checkEntries (2^11375) r455 = true) :=
  ⟨by decide +kernel⟩

def r456 : List ℕ := [1692, 102, 619, 1756, 108, 505, 801, 104, 0, 24, 2344, 1397, 866, 105, 1479, 26, 164, 859, 486, 980, 1429, 658, 762, 1746, 1514]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v456 : PLift (checkEntries (2^11400) r456 = true) :=
  ⟨by decide +kernel⟩

def r457 : List ℕ := [399, 2270, 371, 2441, 255, 565, 2460, 535, 1131, 387, 675, 608, 1598, 651, 489, 1364, 529, 1770, 1580, 247, 574, 534, 885, 619, 46]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v457 : PLift (checkEntries (2^11425) r457 = true) :=
  ⟨by decide +kernel⟩

def r458 : List ℕ := [1788, 132, 2794, 746, 518, 1567, 636, 1669, 977, 170, 1095, 1807, 400, 839, 2424, 321, 647, 2391, 986, 1650, 636, 1353, 930, 1245, 644]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v458 : PLift (checkEntries (2^11450) r458 = true) :=
  ⟨by decide +kernel⟩

def r459 : List ℕ := [530, 1278, 961, 1315, 3010, 2139, 582, 259, 1199, 1270, 1141, 293, 689, 725, 55, 734, 857, 2317, 80, 1762, 729, 2383, 1099, 629, 480]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v459 : PLift (checkEntries (2^11475) r459 = true) :=
  ⟨by decide +kernel⟩

def r460 : List ℕ := [77, 705, 1232, 827, 437, 2679, 1356, 1430, 1489, 717, 1420, 630, 756, 1979, 156, 537, 112, 2037, 1479, 1564, 984, 363, 2484, 2951, 802]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v460 : PLift (checkEntries (2^11500) r460 = true) :=
  ⟨by decide +kernel⟩

def r461 : List ℕ := [403, 3340, 1499, 2306, 0, 966, 595, 362, 292, 1174, 1998, 1161, 687, 467, 20, 2, 431, 276, 225, 1005, 636, 3219, 2948, 1099, 195]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v461 : PLift (checkEntries (2^11525) r461 = true) :=
  ⟨by decide +kernel⟩

def r462 : List ℕ := [2296, 338, 1686, 100, 402, 1582, 1931, 73, 1351, 1670, 588, 437, 1469, 1642, 257, 2212, 1573, 1767, 191, 102, 883, 200, 999, 2968, 1136]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v462 : PLift (checkEntries (2^11550) r462 = true) :=
  ⟨by decide +kernel⟩

def r463 : List ℕ := [691, 307, 195, 1872, 60, 6, 1206, 232, 91, 1976, 1946, 2771, 618, 234, 540, 1812, 743, 837, 2009, 2163, 2275, 414, 871, 934, 40]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v463 : PLift (checkEntries (2^11575) r463 = true) :=
  ⟨by decide +kernel⟩

def r464 : List ℕ := [420, 2654, 1399, 2052, 756, 1070, 1308, 278, 51, 248, 1022, 98, 129, 191, 92, 250, 3214, 90, 1704, 555, 1622, 2781, 54, 20, 773]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v464 : PLift (checkEntries (2^11600) r464 = true) :=
  ⟨by decide +kernel⟩

def r465 : List ℕ := [1405, 154, 53, 1375, 530, 1280, 568, 144, 1106, 1377, 1209, 1444, 2142, 2861, 865, 165, 1726, 1485, 68, 944, 619, 202, 352, 468, 157]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v465 : PLift (checkEntries (2^11625) r465 = true) :=
  ⟨by decide +kernel⟩

def r466 : List ℕ := [1011, 840, 1467, 239, 470, 1829, 219, 679, 177, 241, 1331, 1928, 245, 1731, 685, 42, 537, 513, 342, 1361, 632, 3274, 827, 1286, 686]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v466 : PLift (checkEntries (2^11650) r466 = true) :=
  ⟨by decide +kernel⟩

def r467 : List ℕ := [2622, 512, 0, 281, 2027, 636, 133, 1689, 398, 2848, 531, 638, 62, 1017, 143, 1232, 1244, 78, 0, 506, 746, 831, 1559, 0, 801]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v467 : PLift (checkEntries (2^11675) r467 = true) :=
  ⟨by decide +kernel⟩

def r468 : List ℕ := [504, 153, 0, 1460, 223, 291, 107, 1095, 348, 250, 449, 332, 947, 127, 787, 131, 2953, 763, 511, 207, 453, 858, 785, 2139, 2987]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v468 : PLift (checkEntries (2^11700) r468 = true) :=
  ⟨by decide +kernel⟩

def r469 : List ℕ := [212, 1033, 145, 0, 1139, 3128, 364, 3006, 967, 1032, 150, 84, 1490, 1406, 114, 626, 601, 94, 1305, 616, 101, 3131, 3241, 398, 1197]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v469 : PLift (checkEntries (2^11725) r469 = true) :=
  ⟨by decide +kernel⟩

def r470 : List ℕ := [233, 28, 37, 981, 991, 1239, 715, 1956, 1633, 186, 61, 1001, 53, 1589, 926, 822, 570, 30, 388, 1591, 1610, 70, 1017, 325, 3085]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v470 : PLift (checkEntries (2^11750) r470 = true) :=
  ⟨by decide +kernel⟩

def r471 : List ℕ := [0, 484, 426, 383, 867, 685, 77, 912, 420, 1212, 244, 3431, 377, 2374, 1752, 133, 2060, 1724, 34, 207, 202, 282, 147, 441, 567]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v471 : PLift (checkEntries (2^11775) r471 = true) :=
  ⟨by decide +kernel⟩

def r472 : List ℕ := [372, 1330, 454, 286, 3126, 1098, 3263, 582, 1761, 2012, 2116, 776, 681, 827, 304, 561, 487, 1852, 177, 405, 143, 208, 2006, 109, 228]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v472 : PLift (checkEntries (2^11800) r472 = true) :=
  ⟨by decide +kernel⟩

def r473 : List ℕ := [836, 1292, 1234, 1218, 2109, 558, 1405, 0, 993, 955, 916, 192, 314, 2846, 2825, 2410, 523, 194, 110, 141, 1191, 163, 176, 123, 629]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v473 : PLift (checkEntries (2^11825) r473 = true) :=
  ⟨by decide +kernel⟩

def r474 : List ℕ := [1722, 1629, 1071, 480, 866, 3313, 371, 1519, 119, 482, 50, 1313, 599, 162, 1644, 1598, 52, 2049, 624, 595, 504, 2291, 975, 430, 1734]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v474 : PLift (checkEntries (2^11850) r474 = true) :=
  ⟨by decide +kernel⟩

def r475 : List ℕ := [2345, 0, 618, 654, 1375, 144, 1274, 611, 172, 736, 72, 823, 2528, 2093, 1738, 353, 144, 986, 3239, 162, 212, 339, 3340, 824, 61]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v475 : PLift (checkEntries (2^11875) r475 = true) :=
  ⟨by decide +kernel⟩

def r476 : List ℕ := [940, 737, 70, 3429, 122, 334, 103, 1302, 223, 3301, 1255, 952, 0, 1395, 755, 514, 2200, 2023, 349, 429, 116, 1488, 591, 1458, 181]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v476 : PLift (checkEntries (2^11900) r476 = true) :=
  ⟨by decide +kernel⟩

def r477 : List ℕ := [160, 206, 20, 5, 1160, 231, 268, 63, 2348, 0, 900, 2790, 80, 2052, 409, 725, 1146, 382, 82, 431, 3391, 599, 354, 2248, 361]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v477 : PLift (checkEntries (2^11925) r477 = true) :=
  ⟨by decide +kernel⟩

def r478 : List ℕ := [1897, 776, 601, 356, 1018, 227, 673, 30, 1582, 256, 729, 1256, 1380, 95, 989, 228, 542, 1064, 461, 1059, 1474, 110, 175, 258, 1317]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v478 : PLift (checkEntries (2^11950) r478 = true) :=
  ⟨by decide +kernel⟩

def r479 : List ℕ := [796, 146, 36, 339, 1279, 2178, 573, 148, 0, 617, 646, 1443, 1616, 244, 1020, 1762, 1199, 278, 156, 230, 138, 1708, 1675, 952, 206]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v479 : PLift (checkEntries (2^11975) r479 = true) :=
  ⟨by decide +kernel⟩

def r480 : List ℕ := [448, 1353, 1806, 719, 607, 1699, 2906, 355, 466, 944, 158, 1820, 424, 1487, 0, 211, 1140, 16, 550, 862, 349, 1208, 0, 384, 678]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v480 : PLift (checkEntries (2^12000) r480 = true) :=
  ⟨by decide +kernel⟩

def r481 : List ℕ := [45, 3611, 3, 1418, 738, 3185, 169, 894, 755, 21, 881, 379, 3471, 540, 3303, 2, 2122, 362, 1419, 959, 147, 989, 1855, 2762, 1191]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v481 : PLift (checkEntries (2^12025) r481 = true) :=
  ⟨by decide +kernel⟩

def r482 : List ℕ := [36, 723, 255, 1697, 617, 1359, 235, 2110, 156, 393, 160, 771, 2039, 2150, 1083, 8, 1513, 436, 621, 27, 1088, 226, 1044, 78, 3164]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v482 : PLift (checkEntries (2^12050) r482 = true) :=
  ⟨by decide +kernel⟩

def r483 : List ℕ := [2318, 2199, 804, 581, 554, 0, 984, 395, 1441, 0, 199, 1137, 0, 0, 56, 134, 2889, 1366, 2941, 525, 492, 450, 2503, 198, 0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v483 : PLift (checkEntries (2^12075) r483 = true) :=
  ⟨by decide +kernel⟩

def r484 : List ℕ := [593, 213, 105, 1692, 229, 3327, 657, 1265, 2794, 1086, 603, 331, 438, 397, 381, 369, 1528, 1371, 1191, 2666, 615, 705, 1915, 508, 65]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v484 : PLift (checkEntries (2^12100) r484 = true) :=
  ⟨by decide +kernel⟩

def r485 : List ℕ := [308, 1513, 588, 1678, 702, 233, 2276, 1124, 1571, 954, 198, 307, 670, 2306, 541, 85, 46, 298, 211, 250, 1376, 1692, 1730, 28, 1576]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v485 : PLift (checkEntries (2^12125) r485 = true) :=
  ⟨by decide +kernel⟩

def r486 : List ℕ := [257, 735, 443, 932, 2395, 311, 184, 332, 1344, 1199, 526, 2629, 1521, 627, 341, 2184, 140, 3540, 2441, 934, 1136, 106, 1463, 1009, 174]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v486 : PLift (checkEntries (2^12150) r486 = true) :=
  ⟨by decide +kernel⟩

def r487 : List ℕ := [924, 243, 384, 1434, 195, 1207, 213, 0, 1761, 476, 236, 1044, 0, 2287, 1716, 346, 519, 1728, 732, 224, 818, 109, 526, 2646, 1259]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v487 : PLift (checkEntries (2^12175) r487 = true) :=
  ⟨by decide +kernel⟩

def r488 : List ℕ := [91, 287, 700, 430, 367, 892, 635, 2718, 702, 194, 1698, 541, 1444, 1249, 567, 308, 1170, 1798, 1539, 650, 392, 469, 333, 128, 102]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v488 : PLift (checkEntries (2^12200) r488 = true) :=
  ⟨by decide +kernel⟩

def r489 : List ℕ := [792, 1022, 181, 691, 130, 613, 776, 1703, 518, 500, 480, 1431, 967, 789, 306, 0, 2513, 163, 2988, 478, 315, 3513, 212, 817, 2263]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v489 : PLift (checkEntries (2^12225) r489 = true) :=
  ⟨by decide +kernel⟩

def r490 : List ℕ := [66, 217, 266, 423, 248, 847, 1024, 1347, 1535, 3072, 182, 159, 1041, 729, 3080, 306, 599, 895, 593, 981, 74, 1238, 885, 1852, 1014]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v490 : PLift (checkEntries (2^12250) r490 = true) :=
  ⟨by decide +kernel⟩

def r491 : List ℕ := [2294, 8, 107, 429, 929, 373, 2131, 787, 248, 605, 851, 200, 105, 2316, 636, 1784, 648, 110, 415, 317, 71, 2582, 998, 523, 387]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v491 : PLift (checkEntries (2^12275) r491 = true) :=
  ⟨by decide +kernel⟩

def r492 : List ℕ := [206, 2814, 1842, 220, 101, 1666, 973, 609, 453, 869, 1208, 1795, 1028, 961, 494, 2132, 579, 390, 2574, 692, 3185, 899, 869, 2215, 427]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v492 : PLift (checkEntries (2^12300) r492 = true) :=
  ⟨by decide +kernel⟩

def r493 : List ℕ := [693, 1014, 2118, 726, 631, 0, 1397, 1572, 1723, 1578, 508, 601, 151, 365, 311, 212, 1045, 392, 0, 1741, 231, 990, 2574, 29, 0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v493 : PLift (checkEntries (2^12325) r493 = true) :=
  ⟨by decide +kernel⟩

def r494 : List ℕ := [44, 514, 583, 3713, 109, 683, 244, 634, 103, 728, 406, 2395, 1583, 1467, 1528, 0, 367, 350, 72, 579, 0, 627, 29, 293, 3357]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v494 : PLift (checkEntries (2^12350) r494 = true) :=
  ⟨by decide +kernel⟩

def r495 : List ℕ := [170, 2793, 143, 2849, 121, 411, 292, 1737, 766, 1167, 132, 25, 450, 2341, 2531, 1495, 134, 0, 694, 615, 191, 426, 1871, 1158, 56]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v495 : PLift (checkEntries (2^12375) r495 = true) :=
  ⟨by decide +kernel⟩

def r496 : List ℕ := [258, 251, 2701, 0, 738, 559, 97, 3232, 447, 919, 0, 1854, 943, 2367, 2855, 0, 245, 1508, 1906, 1452, 1464, 538, 2116, 2481, 528]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v496 : PLift (checkEntries (2^12400) r496 = true) :=
  ⟨by decide +kernel⟩

def r497 : List ℕ := [1827, 1106, 517, 1080, 581, 1313, 1763, 755, 226, 218, 2302, 91, 3027, 1381, 988, 1535, 924, 1635, 1000, 1525, 38, 357, 143, 351, 1276]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v497 : PLift (checkEntries (2^12425) r497 = true) :=
  ⟨by decide +kernel⟩

def r498 : List ℕ := [316, 3324, 12, 365, 158, 576, 881, 1213, 309, 366, 488, 662, 1479, 781, 120, 502, 0, 585, 1280, 84, 257, 2595, 323, 48, 969]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v498 : PLift (checkEntries (2^12450) r498 = true) :=
  ⟨by decide +kernel⟩

def r499 : List ℕ := [699, 1663, 902, 601, 1548, 264, 1864, 127, 863, 2874, 1602, 516, 1866, 3180, 2450, 1179, 2252, 414, 1654, 0, 926, 2496, 231, 4, 1642]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v499 : PLift (checkEntries (2^12475) r499 = true) :=
  ⟨by decide +kernel⟩

def r500 : List ℕ := [1366, 349, 874, 717, 1789, 565, 54, 809, 752, 1319, 1619, 728, 381, 152, 1098, 2805, 253, 480, 148, 2703, 492, 279, 1525, 1196, 4]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v500 : PLift (checkEntries (2^12500) r500 = true) :=
  ⟨by decide +kernel⟩

def r501 : List ℕ := [673, 870, 508, 0, 748, 120, 61, 698, 445, 59, 161, 37, 1076, 1625, 2984, 2, 248, 760, 2204, 2677, 53, 723, 250, 1487, 768]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v501 : PLift (checkEntries (2^12525) r501 = true) :=
  ⟨by decide +kernel⟩

def r502 : List ℕ := [406, 1863, 414, 251, 581, 826, 434, 632, 416, 50, 174, 141, 673, 410, 1438, 457, 2600, 1021, 1327, 1693, 1271, 1368, 791, 1704, 141]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v502 : PLift (checkEntries (2^12550) r502 = true) :=
  ⟨by decide +kernel⟩

def r503 : List ℕ := [6, 270, 393, 1036, 2250, 821, 1088, 2627, 1132, 2599, 2319, 111, 1421, 2125, 421, 662, 321, 3548, 873, 978, 1030, 1373, 3712, 3012, 3021]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v503 : PLift (checkEntries (2^12575) r503 = true) :=
  ⟨by decide +kernel⟩

def r504 : List ℕ := [0, 410, 352, 3752, 859, 2131, 0, 1693, 0, 1438, 2985, 21, 992, 283, 2440, 96, 1672, 225, 594, 2017, 1807, 3138, 683, 111, 1433]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v504 : PLift (checkEntries (2^12600) r504 = true) :=
  ⟨by decide +kernel⟩

def r505 : List ℕ := [642, 32, 202, 315, 0, 1950, 744, 492, 1246, 1510, 1611, 2006, 1254, 826, 2824, 235, 320, 985, 590, 100, 532, 266, 920, 843, 592]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v505 : PLift (checkEntries (2^12625) r505 = true) :=
  ⟨by decide +kernel⟩

def r506 : List ℕ := [1868, 165, 0, 3049, 1422, 1982, 1313, 474, 637, 1358, 1504, 856, 95, 980, 45, 1360, 658, 1930, 2224, 1197, 286, 264, 255, 623, 819]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v506 : PLift (checkEntries (2^12650) r506 = true) :=
  ⟨by decide +kernel⟩

def r507 : List ℕ := [55, 287, 180, 222, 299, 202, 667, 35, 2882, 166, 424, 2126, 0, 664, 672, 541, 188, 1887, 691, 2055, 2171, 1493, 937, 156, 444]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v507 : PLift (checkEntries (2^12675) r507 = true) :=
  ⟨by decide +kernel⟩

def r508 : List ℕ := [1442, 2205, 2581, 0, 220, 1839, 1274, 164, 414, 528, 2160, 1081, 2248, 2277, 728, 171, 2541, 2348, 2104, 2060, 2493, 29, 535, 891, 1165]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v508 : PLift (checkEntries (2^12700) r508 = true) :=
  ⟨by decide +kernel⟩

def r509 : List ℕ := [1452, 1104, 445, 971, 3020, 842, 675, 116, 1618, 786, 940, 345, 525, 1940, 1296, 788, 941, 999, 32, 427, 274, 3677, 26, 1368, 1324]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v509 : PLift (checkEntries (2^12725) r509 = true) :=
  ⟨by decide +kernel⟩

def r510 : List ℕ := [1339, 276, 149, 1850, 607, 210, 602, 421, 706, 615, 468, 100, 2580, 3656, 629, 50, 855, 0, 2582, 498, 509, 354, 1466, 984, 880]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v510 : PLift (checkEntries (2^12750) r510 = true) :=
  ⟨by decide +kernel⟩

def r511 : List ℕ := [2071, 610, 211, 1745, 1149, 692, 1428, 733, 646, 651, 133, 787, 642, 459, 1548, 272, 1807, 920, 1017, 1309, 3087, 92, 233, 47, 2416]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v511 : PLift (checkEntries (2^12775) r511 = true) :=
  ⟨by decide +kernel⟩

def r512 : List ℕ := [2141, 77, 1858, 1851, 1093, 1353, 2089, 1682, 257, 171, 1417, 99, 1445, 1942, 731, 1247, 638, 1713, 606, 80, 698, 1248, 1217, 226, 3200]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v512 : PLift (checkEntries (2^12800) r512 = true) :=
  ⟨by decide +kernel⟩

def r513 : List ℕ := [389, 1582, 0, 260, 856, 195, 2650, 435, 1969, 95, 253, 386, 945, 325, 563, 738, 1846, 150, 1868, 918, 222, 1633, 389, 289, 342]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v513 : PLift (checkEntries (2^12825) r513 = true) :=
  ⟨by decide +kernel⟩

def r514 : List ℕ := [118, 892, 775, 445, 299, 1252, 833, 228, 665, 873, 301, 1722, 2244, 3212, 429, 1853, 302, 49, 770, 1021, 1769, 1097, 1117, 45, 1089]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v514 : PLift (checkEntries (2^12850) r514 = true) :=
  ⟨by decide +kernel⟩

def r515 : List ℕ := [250, 138, 41, 894, 2931, 306, 22, 1196, 0, 26, 314, 2409, 1299, 1392, 2108, 1674, 245, 1582, 577, 239, 128, 3449, 3696, 191, 701]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v515 : PLift (checkEntries (2^12875) r515 = true) :=
  ⟨by decide +kernel⟩

def r516 : List ℕ := [1786, 1129, 201, 3259, 193, 1143, 166, 685, 125, 1615, 1526, 1637, 84, 1700, 1862, 2568, 3734, 841, 2030, 2280, 455, 875, 85, 795, 2670]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v516 : PLift (checkEntries (2^12900) r516 = true) :=
  ⟨by decide +kernel⟩

def r517 : List ℕ := [138, 477, 491, 2844, 434, 1133, 2462, 268, 175, 354, 2534, 1861, 2463, 1243, 16, 630, 1088, 472, 3184, 64, 306, 47, 1028, 2933, 736]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v517 : PLift (checkEntries (2^12925) r517 = true) :=
  ⟨by decide +kernel⟩

def r518 : List ℕ := [522, 46, 1708, 2318, 1450, 133, 1063, 1894, 3445, 1274, 926, 239, 717, 1618, 824, 2017, 2512, 34, 438, 1091, 825, 2019, 506, 578, 87]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v518 : PLift (checkEntries (2^12950) r518 = true) :=
  ⟨by decide +kernel⟩

def r519 : List ℕ := [457, 662, 1566, 737, 580, 1398, 1155, 2840, 3683, 262, 16, 1303, 259, 0, 2058, 3834, 1284, 76, 223, 31, 2348, 1229, 1965, 3015, 2221]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v519 : PLift (checkEntries (2^12975) r519 = true) :=
  ⟨by decide +kernel⟩

def r520 : List ℕ := [67, 259, 1065, 412, 665, 0, 503, 978, 1864, 248, 3025, 1313, 0, 1831, 344, 178, 196, 3403, 298, 535, 692, 1427, 779, 1130, 3698]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v520 : PLift (checkEntries (2^13000) r520 = true) :=
  ⟨by decide +kernel⟩

def r521 : List ℕ := [1210, 457, 2475, 1254, 1390, 846, 256, 82, 1248, 0, 402, 2638, 97, 0, 473, 2, 580, 852, 1483, 605, 474, 1245, 313, 373, 1870]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v521 : PLift (checkEntries (2^13025) r521 = true) :=
  ⟨by decide +kernel⟩

def r522 : List ℕ := [1891, 347, 751, 226, 773, 47, 66, 1174, 843, 3164, 2708, 285, 692, 961, 82, 461, 473, 1010, 912, 188, 1134, 1574, 582, 1983, 914]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v522 : PLift (checkEntries (2^13050) r522 = true) :=
  ⟨by decide +kernel⟩

def r523 : List ℕ := [2616, 101, 1636, 204, 785, 3330, 1979, 435, 1638, 162, 957, 834, 706, 437, 359, 25, 1347, 108, 2043, 413, 182, 590, 230, 36, 2412]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v523 : PLift (checkEntries (2^13075) r523 = true) :=
  ⟨by decide +kernel⟩

def r524 : List ℕ := [2163, 101, 1877, 1116, 550, 388, 208, 1352, 632, 2375, 1843, 636, 431, 1371, 501, 458, 399, 1752, 654, 1088, 63, 148, 1619, 367, 0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v524 : PLift (checkEntries (2^13100) r524 = true) :=
  ⟨by decide +kernel⟩

def r525 : List ℕ := [170, 1151, 2140, 649, 310, 452, 1297, 587, 293, 650, 658, 959, 2385, 879, 96, 689, 268, 1073, 31, 2170, 222, 0, 539, 838, 2240]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v525 : PLift (checkEntries (2^13125) r525 = true) :=
  ⟨by decide +kernel⟩

def r526 : List ℕ := [121, 2700, 1664, 550, 840, 1737, 2734, 1907, 1137, 253, 445, 1273, 144, 224, 449, 3891, 1537, 352, 200, 2430, 1440, 548, 515, 2961, 3636]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v526 : PLift (checkEntries (2^13150) r526 = true) :=
  ⟨by decide +kernel⟩

def r527 : List ℕ := [872, 641, 1343, 813, 665, 1613, 453, 213, 157, 637, 218, 94, 12, 121, 956, 996, 1350, 577, 1622, 78, 1122, 1107, 941, 2214, 1024]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v527 : PLift (checkEntries (2^13175) r527 = true) :=
  ⟨by decide +kernel⟩

def r528 : List ℕ := [28, 973, 1113, 158, 445, 541, 45, 2664, 623, 513, 1862, 359, 442, 402, 1241, 514, 1285, 58, 994, 189, 2629, 200, 1753, 73, 488]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v528 : PLift (checkEntries (2^13200) r528 = true) :=
  ⟨by decide +kernel⟩

def r529 : List ℕ := [1339, 126, 2449, 414, 1015, 93, 63, 1253, 1155, 226, 1017, 318, 445, 642, 123, 782, 1114, 1528, 2528, 1027, 700, 1863, 1851, 912, 760]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v529 : PLift (checkEntries (2^13225) r529 = true) :=
  ⟨by decide +kernel⟩

def r530 : List ℕ := [860, 1316, 2582, 2284, 1394, 86, 383, 1034, 1549, 349, 0, 2435, 2259, 6, 1258, 86, 569, 1117, 584, 2716, 259, 733, 2162, 2183, 427]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v530 : PLift (checkEntries (2^13250) r530 = true) :=
  ⟨by decide +kernel⟩

def r531 : List ℕ := [3778, 323, 980, 62, 681, 2216, 1466, 129, 311, 0, 505, 754, 597, 131, 2215, 830, 2742, 404, 944, 445, 800, 252, 206, 91, 818]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v531 : PLift (checkEntries (2^13275) r531 = true) :=
  ⟨by decide +kernel⟩

def r532 : List ℕ := [446, 1139, 140, 487, 190, 576, 96, 159, 291, 33, 793, 138, 1988, 637, 470, 1642, 3307, 2351, 547, 816, 296, 1210, 48, 844, 977]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v532 : PLift (checkEntries (2^13300) r532 = true) :=
  ⟨by decide +kernel⟩

def r533 : List ℕ := [0, 103, 583, 148, 344, 0, 961, 1584, 576, 544, 2808, 3049, 841, 538, 140, 546, 105, 207, 372, 47, 1466, 2072, 273, 1419, 196]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v533 : PLift (checkEntries (2^13325) r533 = true) :=
  ⟨by decide +kernel⟩

def r534 : List ℕ := [1394, 42, 1620, 275, 366, 1705, 592, 102, 118, 327, 156, 522, 1288, 104, 989, 2044, 1103, 535, 1340, 117, 990, 0, 57, 783, 1923]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v534 : PLift (checkEntries (2^13350) r534 = true) :=
  ⟨by decide +kernel⟩

def r535 : List ℕ := [203, 896, 1480, 1950, 819, 345, 1267, 1915, 249, 2114, 1548, 566, 1051, 2734, 443, 2620, 379, 496, 878, 0, 199, 231, 495, 87, 437]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v535 : PLift (checkEntries (2^13375) r535 = true) :=
  ⟨by decide +kernel⟩

def r536 : List ℕ := [629, 260, 641, 165, 1852, 328, 1957, 2032, 0, 900, 1444, 471, 1715, 190, 1905, 653, 295, 490, 701, 0, 1189, 166, 417, 29, 2485]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v536 : PLift (checkEntries (2^13400) r536 = true) :=
  ⟨by decide +kernel⟩

def r537 : List ℕ := [373, 415, 130, 449, 2306, 3502, 402, 225, 18, 1772, 956, 216, 1683, 287, 913, 331, 676, 2728, 987, 1113, 2723, 88, 296, 1874, 1135]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v537 : PLift (checkEntries (2^13425) r537 = true) :=
  ⟨by decide +kernel⟩

def r538 : List ℕ := [1483, 2418, 1896, 1093, 374, 1013, 160, 67, 1258, 3645, 476, 125, 391, 18, 5, 2002, 1333, 303, 2139, 1732, 299, 1998, 707, 3057, 678]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v538 : PLift (checkEntries (2^13450) r538 = true) :=
  ⟨by decide +kernel⟩

def r539 : List ℕ := [499, 43, 1163, 380, 1471, 0, 618, 41, 1369, 407, 2190, 116, 695, 922, 1371, 306, 1545, 3447, 939, 1091, 2054, 358, 1211, 1160, 1973]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v539 : PLift (checkEntries (2^13475) r539 = true) :=
  ⟨by decide +kernel⟩

def r540 : List ℕ := [310, 222, 284, 2072, 1162, 219, 701, 1505, 78, 453, 59, 36, 843, 589, 1459, 740, 184, 1555, 2427, 433, 1713, 2667, 4022, 889, 1196]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v540 : PLift (checkEntries (2^13500) r540 = true) :=
  ⟨by decide +kernel⟩

def r541 : List ℕ := [1270, 17, 2449, 0, 222, 308, 343, 1020, 86, 2800, 173, 1790, 1215, 316, 1409, 2, 948, 3104, 262, 413, 285, 1337, 1030, 710, 264]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v541 : PLift (checkEntries (2^13525) r541 = true) :=
  ⟨by decide +kernel⟩

def r542 : List ℕ := [29, 2875, 753, 338, 278, 266, 31, 81, 1276, 340, 1944, 268, 757, 395, 3643, 1256, 1841, 1616, 400, 2806, 91, 1108, 3499, 469, 55]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v542 : PLift (checkEntries (2^13550) r542 = true) :=
  ⟨by decide +kernel⟩

def r543 : List ℕ := [138, 214, 473, 1414, 490, 547, 1177, 795, 1764, 378, 1539, 0, 650, 1003, 1058, 1227, 603, 828, 519, 66, 0, 1677, 1287, 535, 300]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v543 : PLift (checkEntries (2^13575) r543 = true) :=
  ⟨by decide +kernel⟩

def r544 : List ℕ := [111, 1492, 2784, 1779, 218, 1474, 1829, 1839, 1385, 124, 2609, 169, 728, 445, 1509, 125, 228, 343, 740, 2034, 373, 519, 2142, 1297, 1349]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v544 : PLift (checkEntries (2^13600) r544 = true) :=
  ⟨by decide +kernel⟩

def r545 : List ℕ := [3696, 1331, 633, 1610, 122, 118, 408, 1108, 131, 1684, 462, 3414, 1240, 1110, 19, 834, 0, 564, 242, 7, 105, 98, 2915, 517, 1923]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v545 : PLift (checkEntries (2^13625) r545 = true) :=
  ⟨by decide +kernel⟩

def r546 : List ℕ := [958, 406, 1714, 1668, 201, 466, 42, 1276, 2052, 295, 663, 165, 415, 901, 314, 140, 22, 2047, 1009, 251, 1068, 81, 215, 113, 493]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v546 : PLift (checkEntries (2^13650) r546 = true) :=
  ⟨by decide +kernel⟩

def r547 : List ℕ := [13, 691, 1042, 330, 2763, 24, 438, 2543, 1163, 1512, 229, 2775, 137, 169, 1823, 1021, 1622, 1054, 1721, 1184, 281, 2921, 1525, 1863, 2358]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v547 : PLift (checkEntries (2^13675) r547 = true) :=
  ⟨by decide +kernel⟩

def r548 : List ℕ := [1080, 38, 812, 1526, 2452, 1754, 496, 1147, 1821, 873, 1078, 1071, 453, 1185, 389, 2359, 3918, 9, 419, 727, 449, 250, 1638, 1045, 55]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v548 : PLift (checkEntries (2^13700) r548 = true) :=
  ⟨by decide +kernel⟩

def r549 : List ℕ := [283, 710, 1238, 1708, 0, 2233, 217, 0, 2386, 35, 97, 1606, 1307, 135, 89, 171, 99, 1891, 33, 2076, 167, 0, 330, 916, 2340]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v549 : PLift (checkEntries (2^13725) r549 = true) :=
  ⟨by decide +kernel⟩

def r550 : List ℕ := [571, 58, 3870, 995, 187, 1868, 532, 48, 928, 3174, 1436, 1256, 469, 1319, 949, 1479, 34, 73, 101, 999, 1059, 2354, 2084, 1160, 398]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v550 : PLift (checkEntries (2^13750) r550 = true) :=
  ⟨by decide +kernel⟩

def r551 : List ℕ := [1726, 2362, 785, 1485, 581, 1547, 1065, 382, 491, 1487, 1823, 2622, 108, 1298, 225, 54, 351, 1890, 3, 970, 644, 515, 61, 1716, 1531]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v551 : PLift (checkEntries (2^13775) r551 = true) :=
  ⟨by decide +kernel⟩

def r552 : List ℕ := [817, 3759, 938, 181, 2883, 1186, 410, 664, 940, 21, 3329, 108, 159, 1158, 537, 937, 100, 110, 474, 550, 628, 1046, 1736, 329, 339]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v552 : PLift (checkEntries (2^13800) r552 = true) :=
  ⟨by decide +kernel⟩

def r553 : List ℕ := [558, 963, 201, 776, 2723, 3071, 3660, 403, 484, 2857, 1137, 1403, 206, 319, 1385, 2575, 211, 1090, 474, 414, 832, 1234, 354, 408, 205]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v553 : PLift (checkEntries (2^13825) r553 = true) :=
  ⟨by decide +kernel⟩

def r554 : List ℕ := [2093, 592, 322, 371, 1008, 2860, 1604, 594, 461, 1024, 2897, 1203, 562, 993, 1072, 1884, 72, 156, 142, 682, 9, 1225, 74, 1108, 139]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v554 : PLift (checkEntries (2^13850) r554 = true) :=
  ⟨by decide +kernel⟩

def r555 : List ℕ := [100, 323, 266, 1196, 285, 393, 333, 1397, 1706, 329, 630, 187, 2070, 1092, 226, 1725, 1673, 1426, 459, 293, 1540, 341, 1396, 2260, 233]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v555 : PLift (checkEntries (2^13875) r555 = true) :=
  ⟨by decide +kernel⟩

def r556 : List ℕ := [1669, 3135, 1210, 1813, 3273, 1576, 84, 100, 3045, 513, 1669, 2360, 435, 1908, 754, 273, 412, 315, 63, 1027, 268, 494, 341, 819, 2638]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v556 : PLift (checkEntries (2^13900) r556 = true) :=
  ⟨by decide +kernel⟩

def r557 : List ℕ := [429, 863, 592, 0, 1290, 256, 3072, 1701, 1028, 2943, 2667, 2789, 637, 2524, 0, 656, 990, 0, 664, 1989, 1741, 2323, 301, 2108, 3357]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v557 : PLift (checkEntries (2^13925) r557 = true) :=
  ⟨by decide +kernel⟩

def r558 : List ℕ := [1057, 735, 231, 1050, 514, 148, 266, 154, 608, 3081, 140, 1679, 120, 1311, 477, 247, 142, 0, 52, 1507, 324, 1612, 3744, 1083, 2168]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v558 : PLift (checkEntries (2^13950) r558 = true) :=
  ⟨by decide +kernel⟩

def r559 : List ℕ := [562, 2080, 158, 1597, 1610, 1325, 474, 860, 697, 3864, 1355, 468, 503, 862, 703, 1883, 613, 1532, 49, 670, 1516, 2309, 2157, 640, 296]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v559 : PLift (checkEntries (2^13975) r559 = true) :=
  ⟨by decide +kernel⟩

def r560 : List ℕ := [227, 305, 282, 82, 751, 238, 229, 1465, 1500, 1147, 654, 489, 2162, 1823, 2140, 1888, 595, 1228, 1336, 245, 165, 669, 2483, 3344, 3705]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v560 : PLift (checkEntries (2^14000) r560 = true) :=
  ⟨by decide +kernel⟩

def r561 : List ℕ := [506, 166, 562, 267, 398, 1146, 890, 20, 691, 1956, 2224, 3168, 255, 1006, 2096, 2, 1290, 138, 3003, 626, 1237, 2181, 110, 706, 1472]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v561 : PLift (checkEntries (2^14025) r561 = true) :=
  ⟨by decide +kernel⟩

def r562 : List ℕ := [0, 3697, 737, 670, 2379, 172, 1588, 501, 2498, 0, 151, 159, 148, 612, 1142, 2761, 2192, 348, 609, 734, 1555, 294, 415, 1126, 3749]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v562 : PLift (checkEntries (2^14050) r562 = true) :=
  ⟨by decide +kernel⟩

def r563 : List ℕ := [383, 3487, 287, 683, 1592, 1271, 3396, 164, 2474, 1369, 1114, 617, 485, 1464, 2934, 615, 171, 66, 319, 1530, 2453, 1431, 2541, 588, 20]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v563 : PLift (checkEntries (2^14075) r563 = true) :=
  ⟨by decide +kernel⟩

def r564 : List ℕ := [1591, 657, 3332, 576, 1448, 444, 493, 1188, 190, 3052, 209, 710, 426, 398, 311, 245, 2130, 746, 90, 3384, 214, 1311, 4242, 3018, 155]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v564 : PLift (checkEntries (2^14100) r564 = true) :=
  ⟨by decide +kernel⟩

def r565 : List ℕ := [555, 2817, 1865, 1843, 1346, 1251, 0, 332, 133, 791, 2018, 9, 932, 353, 93, 0, 2962, 522, 2564, 293, 270, 3261, 43, 1829, 47]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v565 : PLift (checkEntries (2^14125) r565 = true) :=
  ⟨by decide +kernel⟩

def r566 : List ℕ := [745, 37, 2670, 221, 436, 237, 1099, 276, 2655, 21, 193, 72, 515, 652, 1471, 52, 704, 479, 317, 2309, 2957, 2231, 1221, 959, 1189]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v566 : PLift (checkEntries (2^14150) r566 = true) :=
  ⟨by decide +kernel⟩

def r567 : List ℕ := [0, 826, 1284, 1978, 2194, 1491, 401, 535, 1574, 1773, 2196, 459, 299, 764, 773, 2061, 490, 1144, 1106, 1469, 1529, 1515, 1142, 1591, 1733]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v567 : PLift (checkEntries (2^14175) r567 = true) :=
  ⟨by decide +kernel⟩

def r568 : List ℕ := [880, 1166, 732, 414, 1585, 637, 523, 1932, 6, 416, 629, 639, 1801, 2016, 298, 23, 3049, 804, 362, 45, 508, 307, 865, 754, 228]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v568 : PLift (checkEntries (2^14200) r568 = true) :=
  ⟨by decide +kernel⟩

def r569 : List ℕ := [1837, 1681, 567, 1556, 28, 440, 1325, 3010, 670, 2232, 1031, 416, 199, 1342, 233, 2947, 41, 417, 17, 554, 530, 1076, 163, 745, 1789]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v569 : PLift (checkEntries (2^14225) r569 = true) :=
  ⟨by decide +kernel⟩

def r570 : List ℕ := [551, 457, 464, 0, 247, 2240, 290, 2954, 1328, 1050, 851, 130, 291, 305, 353, 2771, 1920, 38, 2037, 985, 282, 53, 152, 678, 904]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v570 : PLift (checkEntries (2^14250) r570 = true) :=
  ⟨by decide +kernel⟩

def r571 : List ℕ := [474, 214, 1092, 1096, 252, 348, 178, 757, 2682, 1232, 1089, 904, 378, 584, 960, 390, 52, 423, 379, 87, 1633, 281, 1026, 995, 893]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v571 : PLift (checkEntries (2^14275) r571 = true) :=
  ⟨by decide +kernel⟩

def r572 : List ℕ := [2480, 1285, 1203, 16, 2113, 526, 1129, 242, 840, 323, 415, 216, 1636, 3039, 945, 551, 3884, 924, 228, 222, 65, 394, 560, 1343, 166]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v572 : PLift (checkEntries (2^14300) r572 = true) :=
  ⟨by decide +kernel⟩

def r573 : List ℕ := [1281, 2933, 459, 1075, 402, 161, 1288, 391, 801, 2763, 1256, 2301, 2720, 220, 134, 1833, 1147, 79, 587, 222, 3475, 2302, 3015, 2826, 589]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v573 : PLift (checkEntries (2^14325) r573 = true) :=
  ⟨by decide +kernel⟩

def r574 : List ℕ := [528, 1934, 3405, 600, 978, 2367, 1008, 250, 9, 0, 915, 497, 929, 186, 860, 1215, 291, 4192, 2294, 413, 164, 327, 472, 1983, 3243]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v574 : PLift (checkEntries (2^14350) r574 = true) :=
  ⟨by decide +kernel⟩

def r575 : List ℕ := [176, 388, 2899, 944, 0, 3260, 3013, 1981, 650, 1234, 0, 1965, 900, 206, 748, 453, 1379, 1053, 86, 1153, 1785, 1975, 3180, 232, 2826]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v575 : PLift (checkEntries (2^14375) r575 = true) :=
  ⟨by decide +kernel⟩

def r576 : List ℕ := [321, 499, 875, 1689, 2382, 142, 383, 988, 2599, 343, 4, 1239, 3371, 491, 339, 642, 86, 196, 113, 10, 908, 442, 1854, 3815, 751]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v576 : PLift (checkEntries (2^14400) r576 = true) :=
  ⟨by decide +kernel⟩

def r577 : List ℕ := [336, 503, 1725, 2950, 1337, 1109, 1075, 515, 135, 396, 23, 1960, 38, 794, 79, 69, 1231, 1962, 2037, 634, 438, 2403, 263, 699, 1099]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v577 : PLift (checkEntries (2^14425) r577 = true) :=
  ⟨by decide +kernel⟩

def r578 : List ℕ := [39, 433, 1476, 3344, 56, 368, 3925, 358, 1079, 1423, 110, 2284, 217, 1728, 320, 860, 688, 67, 1468, 739, 360, 397, 187, 1992, 875]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v578 : PLift (checkEntries (2^14450) r578 = true) :=
  ⟨by decide +kernel⟩

def r579 : List ℕ := [636, 601, 398, 212, 20, 621, 153, 280, 1931, 3277, 412, 2830, 887, 851, 2169, 3229, 0, 112, 0, 962, 2171, 818, 479, 3536, 2833]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v579 : PLift (checkEntries (2^14475) r579 = true) :=
  ⟨by decide +kernel⟩

def r580 : List ℕ := [1305, 271, 314, 52, 93, 1239, 131, 498, 137, 145, 2493, 413, 2161, 894, 190, 1463, 1000, 209, 350, 14, 27, 814, 1090, 203, 119]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v580 : PLift (checkEntries (2^14500) r580 = true) :=
  ⟨by decide +kernel⟩

def r581 : List ℕ := [476, 535, 3, 1807, 1118, 2778, 1412, 797, 74, 179, 187, 557, 741, 147, 1261, 2, 2427, 1046, 2008, 1784, 1096, 1686, 101, 35, 841]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v581 : PLift (checkEntries (2^14525) r581 = true) :=
  ⟨by decide +kernel⟩

def r582 : List ℕ := [221, 84, 352, 130, 281, 571, 747, 1029, 207, 1936, 4112, 1468, 487, 1557, 133, 155, 461, 835, 1958, 1336, 233, 1194, 1840, 1664, 1189]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v582 : PLift (checkEntries (2^14550) r582 = true) :=
  ⟨by decide +kernel⟩

def r583 : List ℕ := [579, 235, 513, 378, 66, 749, 581, 167, 647, 1050, 2964, 60, 2157, 115, 102, 2155, 321, 438, 1642, 1268, 860, 359, 2519, 1191, 1631]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v583 : PLift (checkEntries (2^14575) r583 = true) :=
  ⟨by decide +kernel⟩

def r584 : List ℕ := [159, 333, 3745, 701, 2717, 1333, 510, 1099, 1407, 157, 1392, 2465, 217, 504, 1850, 211, 280, 1417, 2854, 981, 72, 2242, 717, 961, 454]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v584 : PLift (checkEntries (2^14600) r584 = true) :=
  ⟨by decide +kernel⟩

def r585 : List ℕ := [865, 202, 471, 592, 2969, 199, 326, 412, 1414, 114, 618, 1961, 940, 357, 761, 1264, 902, 99, 602, 51, 1216, 497, 1526, 1634, 863]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v585 : PLift (checkEntries (2^14625) r585 = true) :=
  ⟨by decide +kernel⟩

def r586 : List ℕ := [83, 841, 295, 1174, 1185, 818, 152, 677, 1481, 1673, 3061, 996, 788, 123, 420, 666, 1085, 3213, 1620, 696, 1223, 0, 200, 1315, 267]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v586 : PLift (checkEntries (2^14650) r586 = true) :=
  ⟨by decide +kernel⟩

def r587 : List ℕ := [331, 88, 170, 219, 744, 269, 0, 90, 1226, 1066, 440, 231, 1144, 1059, 1509, 67, 1908, 1951, 418, 782, 1575, 9, 2555, 1939, 1473]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v587 : PLift (checkEntries (2^14675) r587 = true) :=
  ⟨by decide +kernel⟩

def r588 : List ℕ := [1881, 3705, 2093, 412, 833, 527, 511, 1924, 2814, 2083, 2311, 1446, 92, 412, 2497, 97, 1681, 650, 202, 1152, 1100, 330, 592, 297, 0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v588 : PLift (checkEntries (2^14700) r588 = true) :=
  ⟨by decide +kernel⟩

def r589 : List ℕ := [1154, 482, 1220, 1675, 1646, 622, 1375, 892, 198, 2493, 415, 3275, 470, 327, 582, 1900, 395, 729, 3616, 328, 119, 199, 308, 151, 1989]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v589 : PLift (checkEntries (2^14725) r589 = true) :=
  ⟨by decide +kernel⟩

def r590 : List ℕ := [3174, 282, 1180, 187, 2881, 2905, 2549, 4318, 1055, 559, 646, 364, 1337, 860, 1386, 233, 1463, 58, 477, 987, 427, 563, 208, 861, 881]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v590 : PLift (checkEntries (2^14750) r590 = true) :=
  ⟨by decide +kernel⟩

def r591 : List ℕ := [2877, 1029, 29, 257, 228, 3841, 1601, 2226, 278, 1639, 630, 3114, 1193, 1554, 213, 371, 2091, 2371, 25, 983, 2181, 373, 1607, 785, 423]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v591 : PLift (checkEntries (2^14775) r591 = true) :=
  ⟨by decide +kernel⟩

def r592 : List ℕ := [556, 758, 486, 267, 3782, 457, 1950, 672, 621, 3104, 1102, 138, 572, 1807, 971, 315, 2132, 948, 310, 2328, 191, 1091, 2125, 0, 1351]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v592 : PLift (checkEntries (2^14800) r592 = true) :=
  ⟨by decide +kernel⟩

def r593 : List ℕ := [1406, 655, 1245, 29, 996, 547, 739, 1079, 2079, 1403, 86, 76, 398, 1552, 848, 1791, 88, 379, 247, 661, 1761, 2874, 276, 2450, 249]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v593 : PLift (checkEntries (2^14825) r593 = true) :=
  ⟨by decide +kernel⟩

def r594 : List ℕ := [336, 1417, 2403, 401, 98, 1164, 247, 483, 1471, 570, 252, 979, 1550, 553, 0, 3401, 42, 211, 1634, 1771, 633, 1225, 79, 658, 239]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v594 : PLift (checkEntries (2^14850) r594 = true) :=
  ⟨by decide +kernel⟩

def r595 : List ℕ := [230, 1288, 896, 223, 851, 127, 562, 383, 3204, 873, 235, 944, 1591, 1754, 923, 159, 1769, 197, 136, 2917, 3715, 263, 733, 209, 767]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v595 : PLift (checkEntries (2^14875) r595 = true) :=
  ⟨by decide +kernel⟩

def r596 : List ℕ := [124, 2286, 85, 1165, 56, 1491, 10, 252, 87, 589, 495, 2017, 1226, 291, 2627, 2373, 1704, 372, 508, 613, 861, 958, 88, 987, 510]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v596 : PLift (checkEntries (2^14900) r596 = true) :=
  ⟨by decide +kernel⟩

def r597 : List ℕ := [11, 1256, 317, 71, 49, 37, 1739, 798, 127, 1754, 1594, 462, 667, 1870, 378, 3865, 422, 533, 669, 1361, 1367, 3618, 208, 250, 389]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v597 : PLift (checkEntries (2^14925) r597 = true) :=
  ⟨by decide +kernel⟩

def r598 : List ℕ := [879, 521, 874, 29, 802, 97, 27, 476, 1165, 1095, 1407, 190, 398, 2268, 0, 3399, 1399, 1199, 557, 251, 1334, 394, 26, 717, 810]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v598 : PLift (checkEntries (2^14950) r598 = true) :=
  ⟨by decide +kernel⟩

def r599 : List ℕ := [248, 1140, 377, 389, 1272, 39, 2057, 1679, 1738, 0, 1382, 1296, 665, 594, 445, 1784, 322, 415, 1476, 807, 153, 1534, 1144, 991, 1471]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v599 : PLift (checkEntries (2^14975) r599 = true) :=
  ⟨by decide +kernel⟩

def r600 : List ℕ := [988, 2666, 331, 663, 210, 1448, 514, 1184, 504, 0, 2567, 89, 3983, 118, 86, 816, 660, 1348, 4132, 900, 1416, 1446, 2368, 332, 840]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v600 : PLift (checkEntries (2^15000) r600 = true) :=
  ⟨by decide +kernel⟩

def r601 : List ℕ := [884, 271, 0, 0, 499, 2269, 944, 204, 1997, 888, 1540, 2074, 38, 2038, 1406, 2, 1517, 724, 21, 684, 417, 4, 0, 3799, 3547]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v601 : PLift (checkEntries (2^15025) r601 = true) :=
  ⟨by decide +kernel⟩

def r602 : List ℕ := [25, 325, 1421, 2940, 1543, 3756, 609, 660, 2759, 159, 0, 138, 430, 829, 3068, 883, 425, 185, 3103, 267, 291, 1377, 953, 2241, 168]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v602 : PLift (checkEntries (2^15050) r602 = true) :=
  ⟨by decide +kernel⟩

def r603 : List ℕ := [1431, 2081, 426, 2347, 0, 515, 1919, 552, 128, 761, 1194, 507, 638, 14, 1822, 1093, 805, 338, 600, 424, 264, 1373, 890, 1991, 1685]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v603 : PLift (checkEntries (2^15075) r603 = true) :=
  ⟨by decide +kernel⟩

def r604 : List ℕ := [1361, 266, 3969, 641, 1233, 782, 595, 159, 4501, 754, 1506, 117, 247, 217, 296, 274, 642, 1915, 57, 629, 746, 1899, 1382, 3678, 175]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v604 : PLift (checkEntries (2^15100) r604 = true) :=
  ⟨by decide +kernel⟩

def r605 : List ℕ := [215, 626, 168, 2907, 4067, 191, 162, 600, 422, 831, 544, 237, 981, 601, 2455, 52, 3406, 923, 122, 563, 42, 970, 773, 540, 0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v605 : PLift (checkEntries (2^15125) r605 = true) :=
  ⟨by decide +kernel⟩

def r606 : List ℕ := [29, 578, 972, 209, 542, 76, 1369, 1720, 300, 263, 1645, 32, 5, 1329, 2000, 214, 981, 409, 1174, 120, 135, 2939, 241, 402, 3427]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v606 : PLift (checkEntries (2^15150) r606 = true) :=
  ⟨by decide +kernel⟩

def r607 : List ℕ := [1538, 93, 2883, 3632, 2025, 63, 3873, 3234, 2075, 425, 865, 868, 1466, 130, 1094, 111, 1118, 146, 310, 2596, 1832, 3275, 2415, 585, 1236]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v607 : PLift (checkEntries (2^15175) r607 = true) :=
  ⟨by decide +kernel⟩

def r608 : List ℕ := [1268, 2448, 673, 1287, 2150, 112, 848, 1559, 395, 1081, 971, 632, 2403, 289, 1830, 550, 511, 954, 3625, 725, 695, 920, 0, 44, 1161]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v608 : PLift (checkEntries (2^15200) r608 = true) :=
  ⟨by decide +kernel⟩

def r609 : List ℕ := [829, 2818, 150, 32, 1198, 556, 830, 0, 189, 1095, 630, 726, 1205, 423, 1315, 961, 156, 1740, 87, 1388, 1344, 1250, 206, 432, 88]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v609 : PLift (checkEntries (2^15225) r609 = true) :=
  ⟨by decide +kernel⟩

def r610 : List ℕ := [406, 340, 450, 322, 964, 2302, 508, 2387, 248, 775, 473, 2412, 529, 317, 2158, 1188, 1058, 923, 1631, 1755, 2748, 2012, 52, 2037, 1841]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v610 : PLift (checkEntries (2^15250) r610 = true) :=
  ⟨by decide +kernel⟩

def r611 : List ℕ := [92, 1024, 1893, 2269, 21, 322, 1734, 1549, 434, 2120, 4509, 1885, 795, 352, 2025, 257, 1368, 66, 131, 188, 487, 438, 557, 1850, 4308]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v611 : PLift (checkEntries (2^15275) r611 = true) :=
  ⟨by decide +kernel⟩

def r612 : List ℕ := [2420, 864, 67, 899, 921, 550, 3613, 367, 10, 1476, 940, 1493, 658, 488, 12, 3026, 938, 4490, 0, 1112, 113, 236, 569, 2428, 753]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v612 : PLift (checkEntries (2^15300) r612 = true) :=
  ⟨by decide +kernel⟩

def r613 : List ℕ := [1321, 96, 2420, 673, 2406, 945, 7, 0, 1487, 195, 568, 94, 796, 964, 882, 277, 2409, 587, 3255, 1961, 411, 2061, 743, 191, 216]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v613 : PLift (checkEntries (2^15325) r613 = true) :=
  ⟨by decide +kernel⟩

def r614 : List ℕ := [1189, 248, 308, 473, 14, 289, 444, 988, 1714, 26, 510, 1594, 129, 1009, 2472, 816, 3197, 37, 223, 4619, 2897, 1551, 219, 644, 268]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v614 : PLift (checkEntries (2^15350) r614 = true) :=
  ⟨by decide +kernel⟩

def r615 : List ℕ := [505, 292, 2592, 797, 184, 75, 245, 412, 1763, 979, 647, 313, 1050, 2403, 148, 1806, 460, 1233, 435, 768, 3035, 4182, 1006, 4495, 340]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v615 : PLift (checkEntries (2^15375) r615 = true) :=
  ⟨by decide +kernel⟩

def r616 : List ℕ := [770, 929, 600, 454, 388, 3679, 192, 213, 602, 1929, 84, 103, 345, 910, 917, 303, 2781, 557, 3073, 946, 318, 700, 838, 530, 3047]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v616 : PLift (checkEntries (2^15400) r616 = true) :=
  ⟨by decide +kernel⟩

def r617 : List ℕ := [371, 40, 1698, 2143, 1930, 141, 1248, 2529, 363, 31, 1413, 2694, 608, 2062, 373, 44, 710, 1971, 61, 1856, 15, 151, 919, 2141, 350]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v617 : PLift (checkEntries (2^15425) r617 = true) :=
  ⟨by decide +kernel⟩

def r618 : List ℕ := [1252, 1726, 717, 189, 1177, 46, 51, 569, 504, 147, 2039, 671, 1300, 145, 1891, 4432, 19, 459, 1489, 465, 134, 787, 438, 8, 2824]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v618 : PLift (checkEntries (2^15450) r618 = true) :=
  ⟨by decide +kernel⟩

def r619 : List ℕ := [133, 702, 459, 448, 18, 568, 931, 1275, 2432, 979, 1985, 263, 546, 567, 575, 1153, 0, 488, 1996, 1819, 475, 510, 3756, 376, 583]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v619 : PLift (checkEntries (2^15475) r619 = true) :=
  ⟨by decide +kernel⟩

def r620 : List ℕ := [1968, 2087, 419, 1042, 2773, 105, 232, 545, 2906, 1850, 324, 685, 984, 444, 891, 0, 239, 687, 763, 1968, 504, 683, 1312, 276, 2061]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v620 : PLift (checkEntries (2^15500) r620 = true) :=
  ⟨by decide +kernel⟩

def r621 : List ℕ := [261, 376, 53, 154, 526, 388, 72, 230, 331, 2346, 459, 3793, 101, 3512, 292, 2, 2238, 3280, 32, 1047, 78, 173, 1927, 1781, 1066]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v621 : PLift (checkEntries (2^15525) r621 = true) :=
  ⟨by decide +kernel⟩

def r622 : List ℕ := [537, 311, 1264, 360, 225, 605, 792, 117, 374, 3031, 227, 3447, 479, 128, 376, 511, 1647, 676, 1082, 364, 1467, 478, 2371, 2844, 198]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v622 : PLift (checkEntries (2^15550) r622 = true) :=
  ⟨by decide +kernel⟩

def r623 : List ℕ := [56, 50, 4638, 3370, 682, 514, 476, 2752, 958, 532, 1184, 41, 1206, 1740, 226, 385, 47, 1265, 910, 1310, 265, 42, 452, 1918, 103]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v623 : PLift (checkEntries (2^15575) r623 = true) :=
  ⟨by decide +kernel⟩

def r624 : List ℕ := [852, 496, 305, 659, 723, 962, 850, 75, 1486, 4462, 586, 0, 1574, 77, 679, 3503, 414, 90, 0, 78, 1500, 1304, 1282, 291, 220]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v624 : PLift (checkEntries (2^15600) r624 = true) :=
  ⟨by decide +kernel⟩

def r625 : List ℕ := [2261, 0, 1777, 580, 819, 1665, 1817, 17, 1076, 89, 446, 1809, 1778, 1282, 1251, 91, 159, 1980, 1086, 2180, 339, 747, 129, 62, 486]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v625 : PLift (checkEntries (2^15625) r625 = true) :=
  ⟨by decide +kernel⟩

def r626 : List ℕ := [1277, 97, 279, 17, 206, 134, 270, 680, 968, 122, 3528, 221, 679, 2500, 1271, 924, 541, 1240, 1602, 3259, 934, 584, 1465, 1712, 731]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v626 : PLift (checkEntries (2^15650) r626 = true) :=
  ⟨by decide +kernel⟩

def r627 : List ℕ := [1807, 155, 2400, 372, 405, 430, 754, 1205, 2818, 374, 220, 115, 2331, 566, 781, 2420, 111, 2572, 576, 303, 742, 450, 1342, 165, 353]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v627 : PLift (checkEntries (2^15675) r627 = true) :=
  ⟨by decide +kernel⟩

def r628 : List ℕ := [1297, 3220, 782, 160, 167, 947, 2580, 1888, 17, 0, 0, 25, 2077, 423, 587, 772, 1076, 2103, 387, 1757, 443, 746, 1057, 1075, 1596]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v628 : PLift (checkEntries (2^15700) r628 = true) :=
  ⟨by decide +kernel⟩

def r629 : List ℕ := [836, 771, 1843, 174, 1346, 220, 130, 2750, 932, 207, 2063, 1600, 1844, 150, 683, 49, 1695, 4534, 715, 1121, 196, 322, 206, 2040, 183]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v629 : PLift (checkEntries (2^15725) r629 = true) :=
  ⟨by decide +kernel⟩

def r630 : List ℕ := [5, 1569, 901, 302, 2231, 38, 77, 760, 659, 3150, 1325, 1516, 690, 43, 143, 127, 1094, 200, 557, 45, 1974, 1028, 2159, 308, 937]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v630 : PLift (checkEntries (2^15750) r630 = true) :=
  ⟨by decide +kernel⟩

def r631 : List ℕ := [59, 630, 888, 478, 1466, 939, 997, 1051, 539, 126, 2088, 525, 96, 104, 7, 625, 112, 267, 765, 1162, 461, 310, 1994, 2058, 439]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v631 : PLift (checkEntries (2^15775) r631 = true) :=
  ⟨by decide +kernel⟩

def r632 : List ℕ := [343, 3713, 603, 38, 2214, 4566, 445, 174, 800, 2595, 2224, 845, 451, 436, 1367, 1046, 1691, 2825, 873, 294, 7, 741, 1337, 1586, 238]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v632 : PLift (checkEntries (2^15800) r632 = true) :=
  ⟨by decide +kernel⟩

def r633 : List ℕ := [892, 359, 379, 1078, 2133, 1267, 766, 3079, 19, 1186, 2001, 752, 223, 517, 2914, 1187, 163, 3045, 3834, 221, 1309, 1810, 1230, 2613, 3322]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v633 : PLift (checkEntries (2^15825) r633 = true) :=
  ⟨by decide +kernel⟩

def r634 : List ℕ := [167, 3653, 1304, 343, 616, 2952, 364, 0, 921, 3173, 1315, 1616, 1476, 768, 67, 1646, 428, 742, 1743, 720, 844, 2370, 1002, 1179, 849]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v634 : PLift (checkEntries (2^15850) r634 = true) :=
  ⟨by decide +kernel⟩

def r635 : List ℕ := [721, 533, 1202, 128, 627, 2512, 3576, 1626, 1879, 503, 2726, 592, 270, 175, 2169, 215, 1542, 1150, 938, 146, 1442, 2951, 1084, 2367, 1241]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v635 : PLift (checkEntries (2^15875) r635 = true) :=
  ⟨by decide +kernel⟩

def r636 : List ℕ := [353, 2193, 1885, 1337, 423, 215, 2904, 1180, 31, 563, 860, 136, 231, 3133, 570, 373, 2739, 492, 692, 911, 63, 16, 1564, 381, 1207]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v636 : PLift (checkEntries (2^15900) r636 = true) :=
  ⟨by decide +kernel⟩

def r637 : List ℕ := [3150, 2746, 935, 518, 1287, 2479, 452, 1044, 1057, 919, 1003, 530, 1623, 1743, 4457, 225, 1319, 941, 111, 11, 909, 264, 162, 473, 113]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v637 : PLift (checkEntries (2^15925) r637 = true) :=
  ⟨by decide +kernel⟩

def r638 : List ℕ := [66, 1806, 74, 2964, 351, 431, 822, 3584, 2511, 951, 2120, 89, 213, 105, 11, 2429, 893, 848, 181, 1175, 340, 3907, 2656, 267, 1121]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v638 : PLift (checkEntries (2^15950) r638 = true) :=
  ⟨by decide +kernel⟩

def r639 : List ℕ := [1234, 898, 848, 1111, 202, 1123, 3335, 3130, 1195, 1200, 3649, 1939, 39, 3030, 2167, 187, 844, 1124, 914, 97, 1887, 0, 1203, 2552, 27]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v639 : PLift (checkEntries (2^15975) r639 = true) :=
  ⟨by decide +kernel⟩

def r640 : List ℕ := [703, 1258, 140, 58, 82, 498, 1056, 226, 844, 1853, 20, 415, 394, 282, 2118, 245, 505, 690, 1313, 243, 375, 162, 0, 901, 599]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v640 : PLift (checkEntries (2^16000) r640 = true) :=
  ⟨by decide +kernel⟩

def r641 : List ℕ := [143, 442, 491, 846, 32, 262, 3148, 760, 2231, 56, 27, 387, 2217, 1949, 448, 2, 1229, 708, 763, 4323, 79, 102, 4224, 4238, 147]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v641 : PLift (checkEntries (2^16025) r641 = true) :=
  ⟨by decide +kernel⟩

def r642 : List ℕ := [88, 1468, 1090, 51, 513, 120, 340, 582, 1101, 390, 2070, 2036, 265, 1141, 332, 1837, 878, 429, 758, 1056, 1380, 1467, 2172, 790, 1378]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v642 : PLift (checkEntries (2^16050) r642 = true) :=
  ⟨by decide +kernel⟩

def r643 : List ℕ := [304, 994, 1909, 328, 227, 1543, 1103, 222, 294, 1374, 1549, 2267, 632, 191, 1389, 1193, 14, 693, 1378, 976, 280, 1454, 712, 1224, 1811]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v643 : PLift (checkEntries (2^16075) r643 = true) :=
  ⟨by decide +kernel⟩

def r644 : List ℕ := [96, 577, 465, 944, 1479, 1553, 1278, 1308, 1399, 1110, 1832, 59, 1235, 1505, 186, 432, 526, 1628, 2111, 117, 321, 2179, 1249, 2510, 295]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v644 : PLift (checkEntries (2^16100) r644 = true) :=
  ⟨by decide +kernel⟩

def r645 : List ℕ := [1742, 855, 1174, 498, 2238, 258, 721, 225, 1021, 692, 170, 2790, 147, 1181, 1361, 1057, 2108, 1696, 280, 1539, 155, 1563, 1716, 417, 45]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v645 : PLift (checkEntries (2^16125) r645 = true) :=
  ⟨by decide +kernel⟩

def r646 : List ℕ := [292, 2127, 2415, 80, 888, 47, 1865, 2352, 601, 1179, 15, 0, 264, 3196, 953, 1252, 204, 660, 1432, 121, 3759, 1274, 422, 944, 1652]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v646 : PLift (checkEntries (2^16150) r646 = true) :=
  ⟨by decide +kernel⟩

def r647 : List ℕ := [3868, 1329, 25, 485, 1273, 252, 1178, 139, 2541, 1284, 1010, 1548, 3639, 768, 105, 2775, 1475, 1119, 1045, 448, 2347, 1648, 2490, 117, 104]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v647 : PLift (checkEntries (2^16175) r647 = true) :=
  ⟨by decide +kernel⟩

def r648 : List ℕ := [713, 1485, 1032, 2685, 1073, 170, 1315, 981, 93, 1355, 896, 163, 642, 141, 2138, 4084, 870, 1374, 0, 393, 67, 1068, 317, 599, 401]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v648 : PLift (checkEntries (2^16200) r648 = true) :=
  ⟨by decide +kernel⟩

def r649 : List ℕ := [581, 849, 1070, 3749, 548, 74, 4044, 512, 1089, 3474, 149, 1344, 83, 373, 61, 614, 186, 1005, 10, 513, 171, 407, 1435, 196, 702]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v649 : PLift (checkEntries (2^16225) r649 = true) :=
  ⟨by decide +kernel⟩

def r650 : List ℕ := [130, 665, 1648, 586, 1619, 230, 1446, 728, 415, 577, 2820, 473, 142, 2983, 1966, 216, 627, 189, 556, 570, 312, 3541, 652, 1353, 803]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v650 : PLift (checkEntries (2^16250) r650 = true) :=
  ⟨by decide +kernel⟩

def r651 : List ℕ := [588, 1400, 993, 807, 1354, 1035, 193, 395, 1326, 624, 1532, 245, 2026, 821, 1491, 364, 327, 1889, 3, 1072, 1177, 1804, 99, 18, 1145]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v651 : PLift (checkEntries (2^16275) r651 = true) :=
  ⟨by decide +kernel⟩

def r652 : List ℕ := [504, 1220, 3083, 4834, 881, 1447, 3195, 1072, 235, 819, 844, 3913, 338, 995, 3129, 2146, 624, 757, 368, 1020, 2539, 157, 1478, 886, 116]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v652 : PLift (checkEntries (2^16300) r652 = true) :=
  ⟨by decide +kernel⟩

def r653 : List ℕ := [50, 1337, 242, 590, 165, 138, 647, 563, 244, 881, 438, 140, 306, 353, 662, 543, 157, 1800, 443, 3595, 1283, 180, 332, 265, 444]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v653 : PLift (checkEntries (2^16325) r653 = true) :=
  ⟨by decide +kernel⟩

def r654 : List ℕ := [505, 1047, 1935, 228, 638, 494, 953, 2782, 397, 32, 50, 559, 1216, 4513, 392, 780, 2308, 564, 1101, 1712, 416, 1447, 522, 1309, 1365]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v654 : PLift (checkEntries (2^16350) r654 = true) :=
  ⟨by decide +kernel⟩

def r655 : List ℕ := [604, 489, 503, 859, 1790, 19, 439, 1053, 465, 753, 63, 211, 850, 248, 2651, 9, 112, 1129, 1086, 249, 760, 3329, 748, 493, 0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v655 : PLift (checkEntries (2^16375) r655 = true) :=
  ⟨by decide +kernel⟩

def r656 : List ℕ := [105, 473, 30, 2050, 297, 435, 139, 1326, 944, 509, 280, 469, 3366, 98, 228, 135, 256, 593, 39, 1180, 714, 1030, 2329, 239, 1185]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v656 : PLift (checkEntries (2^16400) r656 = true) :=
  ⟨by decide +kernel⟩

def r657 : List ℕ := [429, 348, 759, 107, 241, 626, 2093, 2348, 1879, 374, 40, 3574, 2162, 1257, 967, 1744, 337, 164, 66, 355, 947, 1079, 2045, 2844, 260]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v657 : PLift (checkEntries (2^16425) r657 = true) :=
  ⟨by decide +kernel⟩

def r658 : List ℕ := [1799, 25, 1279, 620, 1009, 213, 179, 91, 170, 97, 1157, 925, 278, 0, 576, 345, 1619, 1001, 85, 1664, 341, 2698, 224, 565, 1029]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v658 : PLift (checkEntries (2^16450) r658 = true) :=
  ⟨by decide +kernel⟩

def r659 : List ℕ := [1515, 1709, 223, 1022, 802, 732, 1517, 148, 1965, 1115, 504, 394, 1202, 149, 2272, 677, 979, 396, 941, 95, 612, 1295, 1448, 1040, 205]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v659 : PLift (checkEntries (2^16475) r659 = true) :=
  ⟨by decide +kernel⟩

def r660 : List ℕ := [274, 2365, 24, 791, 170, 263, 575, 2440, 26, 1577, 1391, 778, 428, 79, 1128, 204, 423, 3224, 1329, 394, 515, 4, 102, 1178, 373]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v660 : PLift (checkEntries (2^16500) r660 = true) :=
  ⟨by decide +kernel⟩

def r661 : List ℕ := [454, 311, 619, 954, 922, 1688, 759, 1431, 2844, 1947, 1532, 28, 309, 437, 2005, 2, 434, 535, 711, 1843, 1052, 963, 614, 547, 1183]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v661 : PLift (checkEntries (2^16525) r661 = true) :=
  ⟨by decide +kernel⟩

def r662 : List ℕ := [1102, 2622, 36, 247, 2383, 404, 4444, 220, 974, 652, 3094, 101, 454, 494, 1137, 464, 438, 3439, 2894, 496, 1237, 35, 247, 375, 1414]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v662 : PLift (checkEntries (2^16550) r662 = true) :=
  ⟨by decide +kernel⟩

def r663 : List ℕ := [878, 1783, 1721, 732, 376, 1310, 1587, 1455, 795, 37, 1044, 1715, 115, 1208, 600, 129, 3408, 2256, 1076, 1781, 403, 819, 564, 1624, 1364]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v663 : PLift (checkEntries (2^16575) r663 = true) :=
  ⟨by decide +kernel⟩

def r664 : List ℕ := [325, 684, 128, 186, 1350, 2765, 725, 442, 956, 1174, 689, 271, 4338, 248, 942, 702, 2079, 2349, 972, 217, 777, 715, 0, 155, 1044]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v664 : PLift (checkEntries (2^16600) r664 = true) :=
  ⟨by decide +kernel⟩

def r665 : List ℕ := [466, 1838, 238, 17, 2710, 1931, 0, 378, 1614, 880, 597, 1631, 1523, 18, 1016, 1881, 1642, 1403, 2052, 792, 1472, 370, 977, 2403, 3674]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v665 : PLift (checkEntries (2^16625) r665 = true) :=
  ⟨by decide +kernel⟩

def r666 : List ℕ := [151, 521, 404, 897, 0, 291, 1013, 1449, 406, 551, 3126, 1097, 542, 302, 206, 879, 735, 867, 544, 3386, 38, 283, 250, 1241, 2014]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v666 : PLift (checkEntries (2^16650) r666 = true) :=
  ⟨by decide +kernel⟩

def r667 : List ℕ := [1437, 39, 1718, 1921, 450, 8, 1393, 3117, 189, 1442, 2231, 2166, 91, 153, 1318, 623, 487, 436, 372, 731, 388, 723, 945, 211, 640]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v667 : PLift (checkEntries (2^16675) r667 = true) :=
  ⟨by decide +kernel⟩

def r668 : List ℕ := [733, 2045, 2916, 1445, 112, 3016, 755, 369, 711, 707, 1476, 944, 538, 2766, 0, 236, 398, 1595, 1265, 593, 64, 241, 17, 105, 734]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v668 : PLift (checkEntries (2^16700) r668 = true) :=
  ⟨by decide +kernel⟩

def r669 : List ℕ := [912, 2204, 827, 1088, 144, 4525, 2386, 661, 772, 391, 724, 68, 1595, 2923, 196, 232, 124, 255, 1764, 248, 587, 1863, 1185, 14, 722]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v669 : PLift (checkEntries (2^16725) r669 = true) :=
  ⟨by decide +kernel⟩

def r670 : List ℕ := [1322, 0, 613, 61, 0, 2259, 1717, 4708, 2403, 362, 713, 10, 171, 406, 2451, 140, 2274, 2640, 2314, 196, 2528, 2935, 0, 638, 938]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v670 : PLift (checkEntries (2^16750) r670 = true) :=
  ⟨by decide +kernel⟩

def r671 : List ℕ := [1238, 676, 1686, 2700, 1242, 1568, 18, 297, 902, 1025, 847, 2403, 63, 1610, 1701, 2059, 174, 1467, 2552, 1884, 549, 143, 398, 2313, 686]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v671 : PLift (checkEntries (2^16775) r671 = true) :=
  ⟨by decide +kernel⟩

def r672 : List ℕ := [309, 692, 1950, 400, 735, 60, 2668, 1912, 2064, 551, 48, 0, 1794, 3285, 777, 514, 147, 390, 22, 549, 1213, 170, 524, 403, 4356]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v672 : PLift (checkEntries (2^16800) r672 = true) :=
  ⟨by decide +kernel⟩

def r673 : List ℕ := [735, 83, 1565, 251, 3367, 136, 1482, 329, 396, 1214, 391, 679, 441, 528, 1597, 661, 557, 1150, 1100, 1867, 24, 390, 1104, 3597, 347]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v673 : PLift (checkEntries (2^16825) r673 = true) :=
  ⟨by decide +kernel⟩

def r674 : List ℕ := [1260, 381, 1391, 2703, 144, 111, 294, 2571, 331, 64, 239, 1897, 89, 212, 4958, 943, 241, 435, 615, 364, 1807, 2730, 1565, 2617, 328]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v674 : PLift (checkEntries (2^16850) r674 = true) :=
  ⟨by decide +kernel⟩

def r675 : List ℕ := [119, 2066, 87, 112, 560, 1264, 697, 152, 167, 4743, 2065, 3879, 1302, 622, 1123, 1373, 148, 465, 64, 4585, 475, 558, 150, 295, 0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v675 : PLift (checkEntries (2^16875) r675 = true) :=
  ⟨by decide +kernel⟩

def r676 : List ℕ := [1051, 61, 1579, 1112, 2088, 966, 1090, 483, 1248, 2518, 149, 114, 3324, 1272, 1582, 1717, 2046, 1377, 210, 3046, 95, 0, 234, 881, 1106]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v676 : PLift (checkEntries (2^16900) r676 = true) :=
  ⟨by decide +kernel⟩

def r677 : List ℕ := [1612, 138, 179, 1881, 257, 1343, 367, 230, 553, 2122, 1741, 100, 122, 533, 18, 782, 583, 1883, 1118, 997, 72, 3659, 445, 3103, 1461]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v677 : PLift (checkEntries (2^16925) r677 = true) :=
  ⟨by decide +kernel⟩

def r678 : List ℕ := [832, 2071, 478, 131, 609, 4394, 2254, 1186, 2116, 1769, 1144, 1501, 1616, 1881, 1247, 749, 3726, 1641, 1257, 2377, 1408, 1422, 32, 1164, 3271]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v678 : PLift (checkEntries (2^16950) r678 = true) :=
  ⟨by decide +kernel⟩

def r679 : List ℕ := [64, 939, 426, 1218, 1144, 42, 1558, 69, 119, 0, 431, 456, 2712, 71, 1030, 2176, 413, 495, 1139, 72, 1246, 41, 409, 1234, 4443]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v679 : PLift (checkEntries (2^16975) r679 = true) :=
  ⟨by decide +kernel⟩

def r680 : List ℕ := [249, 636, 967, 996, 2809, 587, 334, 521, 426, 193, 2182, 3131, 1049, 1891, 269, 1040, 2545, 450, 749, 3239, 1362, 337, 378, 249, 581]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v680 : PLift (checkEntries (2^17000) r680 = true) :=
  ⟨by decide +kernel⟩

def r681 : List ℕ := [675, 765, 3, 2274, 377, 396, 1502, 2919, 3946, 506, 2828, 86, 1944, 1183, 573, 2, 1566, 523, 601, 1742, 1519, 17, 294, 1512, 722]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v681 : PLift (checkEntries (2^17025) r681 = true) :=
  ⟨by decide +kernel⟩

def r682 : List ℕ := [169, 0, 163, 42, 648, 1774, 1063, 113, 512, 443, 743, 2637, 2686, 727, 1465, 1575, 1370, 505, 868, 231, 831, 243, 2626, 697, 189]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v682 : PLift (checkEntries (2^17050) r682 = true) :=
  ⟨by decide +kernel⟩

def r683 : List ℕ := [239, 833, 694, 1492, 1609, 97, 928, 594, 467, 690, 2548, 1251, 347, 1414, 811, 481, 968, 404, 2160, 555, 1584, 623, 674, 469, 287]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v683 : PLift (checkEntries (2^17075) r683 = true) :=
  ⟨by decide +kernel⟩

def r684 : List ℕ := [3856, 66, 202, 613, 333, 77, 234, 209, 116, 56, 105, 480, 321, 262, 2338, 803, 866, 1687, 210, 277, 305, 4291, 406, 3696, 1076]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v684 : PLift (checkEntries (2^17100) r684 = true) :=
  ⟨by decide +kernel⟩

def r685 : List ℕ := [145, 1428, 3425, 2246, 3697, 838, 147, 771, 945, 876, 866, 171, 743, 18, 2833, 878, 1649, 70, 797, 1620, 1413, 865, 1712, 1765, 809]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v685 : PLift (checkEntries (2^17125) r685 = true) :=
  ⟨by decide +kernel⟩

def r686 : List ℕ := [2485, 0, 222, 189, 1401, 230, 1869, 720, 2592, 143, 1224, 714, 1282, 959, 65, 1378, 3757, 1198, 2230, 3754, 1872, 118, 1047, 964, 697]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v686 : PLift (checkEntries (2^17150) r686 = true) :=
  ⟨by decide +kernel⟩

def r687 : List ℕ := [1395, 1694, 896, 605, 1688, 677, 1100, 158, 785, 521, 1253, 1268, 110, 983, 2070, 1461, 2260, 377, 132, 217, 1027, 559, 288, 83, 750]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v687 : PLift (checkEntries (2^17175) r687 = true) :=
  ⟨by decide +kernel⟩

def r688 : List ℕ := [1908, 1228, 3210, 362, 1372, 591, 394, 158, 1012, 746, 1374, 1961, 1556, 176, 369, 1038, 481, 899, 322, 763, 978, 167, 1507, 1232, 1512]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v688 : PLift (checkEntries (2^17200) r688 = true) :=
  ⟨by decide +kernel⟩

def r689 : List ℕ := [1016, 185, 197, 3762, 439, 1024, 108, 1824, 1092, 322, 929, 297, 131, 1810, 1123, 366, 758, 299, 235, 2671, 1188, 345, 771, 442, 943]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v689 : PLift (checkEntries (2^17225) r689 = true) :=
  ⟨by decide +kernel⟩

def r690 : List ℕ := [3141, 215, 394, 1289, 204, 2450, 295, 1656, 1004, 614, 390, 519, 602, 9, 1637, 2828, 1690, 4167, 82, 327, 93, 316, 13, 57, 813]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v690 : PLift (checkEntries (2^17250) r690 = true) :=
  ⟨by decide +kernel⟩

def r691 : List ℕ := [995, 10, 541, 1349, 268, 132, 1171, 1099, 1475, 1081, 490, 127, 1106, 222, 1094, 1654, 260, 25, 787, 2286, 407, 1475, 2188, 208, 2090]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v691 : PLift (checkEntries (2^17275) r691 = true) :=
  ⟨by decide +kernel⟩

def r692 : List ℕ := [4888, 1246, 343, 1721, 675, 709, 2940, 1883, 771, 325, 2604, 3084, 718, 386, 69, 161, 879, 243, 801, 178, 369, 324, 1087, 199, 1050]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v692 : PLift (checkEntries (2^17300) r692 = true) :=
  ⟨by decide +kernel⟩

def r693 : List ℕ := [1224, 100, 264, 1068, 79, 291, 9, 3170, 644, 489, 286, 863, 473, 718, 1181, 922, 1508, 737, 654, 1763, 682, 971, 160, 77, 118]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v693 : PLift (checkEntries (2^17325) r693 = true) :=
  ⟨by decide +kernel⟩

def r694 : List ℕ := [2485, 572, 95, 679, 3172, 217, 2318, 164, 1279, 642, 1291, 1594, 1128, 387, 1621, 319, 322, 3796, 3277, 3944, 1623, 257, 716, 964, 7]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v694 : PLift (checkEntries (2^17350) r694 = true) :=
  ⟨by decide +kernel⟩

def r695 : List ℕ := [1059, 199, 653, 1123, 366, 1373, 134, 1027, 254, 1523, 218, 429, 154, 1342, 732, 82, 2585, 23, 254, 97, 1877, 825, 361, 45, 48]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v695 : PLift (checkEntries (2^17375) r695 = true) :=
  ⟨by decide +kernel⟩

def r696 : List ℕ := [476, 27, 117, 34, 1117, 91, 2766, 153, 1420, 1943, 1345, 455, 880, 521, 448, 142, 730, 1713, 1914, 523, 1136, 170, 150, 3310, 1570]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v696 : PLift (checkEntries (2^17400) r696 = true) :=
  ⟨by decide +kernel⟩

def r697 : List ℕ := [524, 39, 845, 1193, 795, 487, 526, 1353, 75, 216, 168, 0, 761, 384, 513, 748, 665, 1156, 139, 386, 1901, 1915, 310, 1538, 47]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v697 : PLift (checkEntries (2^17425) r697 = true) :=
  ⟨by decide +kernel⟩

def r698 : List ℕ := [1970, 325, 3431, 509, 611, 248, 1828, 464, 31, 1699, 4977, 717, 499, 1167, 1888, 1343, 3010, 312, 445, 1281, 1654, 0, 498, 313, 35]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v698 : PLift (checkEntries (2^17450) r698 = true) :=
  ⟨by decide +kernel⟩

def r699 : List ℕ := [258, 306, 148, 2964, 638, 257, 739, 307, 1063, 1826, 1944, 2142, 2540, 546, 1070, 3031, 2293, 1433, 695, 4489, 1120, 590, 988, 606, 2555]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v699 : PLift (checkEntries (2^17475) r699 = true) :=
  ⟨by decide +kernel⟩

def r700 : List ℕ := [2449, 1063, 668, 2814, 1697, 495, 1086, 667, 1441, 3462, 793, 2918, 248, 171, 731, 569, 675, 668, 1418, 342, 840, 1244, 1777, 832, 1229]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v700 : PLift (checkEntries (2^17500) r700 = true) :=
  ⟨by decide +kernel⟩

def r701 : List ℕ := [482, 505, 1925, 91, 3545, 386, 1265, 290, 2168, 1544, 1411, 546, 442, 586, 48, 2, 2435, 245, 2609, 677, 23, 2008, 1160, 1780, 2765]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v701 : PLift (checkEntries (2^17525) r701 = true) :=
  ⟨by decide +kernel⟩

def r702 : List ℕ := [346, 1906, 466, 448, 1064, 682, 268, 832, 2209, 2197, 14, 965, 252, 622, 3078, 401, 42, 3438, 1518, 4180, 5023, 1595, 2057, 74, 471]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v702 : PLift (checkEntries (2^17550) r702 = true) :=
  ⟨by decide +kernel⟩

def r703 : List ℕ := [1568, 1908, 97, 282, 1987, 1184, 1194, 1769, 1798, 162, 822, 260, 235, 567, 1725, 229, 918, 397, 0, 1605, 2208, 35, 854, 846, 1129]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v703 : PLift (checkEntries (2^17575) r703 = true) :=
  ⟨by decide +kernel⟩

def r704 : List ℕ := [95, 747, 671, 181, 858, 1381, 746, 9, 4282, 1039, 234, 2838, 647, 43, 1749, 2396, 1077, 563, 1758, 8, 2717, 2473, 3402, 1659, 1712]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v704 : PLift (checkEntries (2^17600) r704 = true) :=
  ⟨by decide +kernel⟩

def r705 : List ℕ := [241, 603, 188, 276, 484, 1044, 253, 1071, 140, 1108, 311, 149, 493, 16, 2101, 109, 208, 415, 722, 491, 740, 2428, 523, 956, 3790]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v705 : PLift (checkEntries (2^17625) r705 = true) :=
  ⟨by decide +kernel⟩

def r706 : List ℕ := [827, 2411, 680, 710, 717, 819, 1207, 2103, 340, 883, 897, 56, 118, 2244, 261, 275, 1037, 916, 255, 381, 1442, 1237, 1513, 13, 646]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v706 : PLift (checkEntries (2^17650) r706 = true) :=
  ⟨by decide +kernel⟩

def r707 : List ℕ := [1535, 182, 374, 140, 3722, 1956, 249, 1262, 1657, 924, 1282, 3000, 1058, 1409, 847, 4636, 1899, 865, 80, 3843, 2132, 1979, 1752, 1997, 75]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v707 : PLift (checkEntries (2^17675) r707 = true) :=
  ⟨by decide +kernel⟩

def r708 : List ℕ := [1237, 2498, 940, 16, 365, 420, 268, 810, 4185, 854, 2053, 215, 1705, 3364, 964, 1719, 4, 486, 214, 554, 1888, 493, 2406, 1635, 569]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v708 : PLift (checkEntries (2^17700) r708 = true) :=
  ⟨by decide +kernel⟩

def r709 : List ℕ := [471, 446, 91, 147, 740, 1315, 526, 1692, 1086, 1155, 502, 36, 1294, 134, 492, 658, 178, 239, 2280, 2362, 526, 471, 781, 310, 853]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v709 : PLift (checkEntries (2^17725) r709 = true) :=
  ⟨by decide +kernel⟩

def r710 : List ℕ := [2364, 1283, 513, 116, 1611, 590, 42, 5080, 26, 153, 91, 791, 23, 2746, 59, 1775, 93, 33, 1291, 676, 1023, 1355, 2442, 2719, 2663]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v710 : PLift (checkEntries (2^17750) r710 = true) :=
  ⟨by decide +kernel⟩

def r711 : List ℕ := [1646, 1025, 446, 40, 4065, 182, 0, 135, 567, 602, 223, 5234, 3404, 179, 288, 963, 93, 3628, 2308, 1967, 1591, 535, 278, 1018, 3243]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v711 : PLift (checkEntries (2^17775) r711 = true) :=
  ⟨by decide +kernel⟩

def r712 : List ℕ := [338, 194, 1740, 286, 500, 261, 943, 433, 2857, 332, 502, 1096, 131, 450, 594, 274, 205, 1718, 512, 144, 417, 275, 2150, 894, 992]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v712 : PLift (checkEntries (2^17800) r712 = true) :=
  ⟨by decide +kernel⟩

def r713 : List ℕ := [1646, 3701, 65, 28, 1090, 397, 577, 473, 67, 704, 914, 560, 1342, 691, 634, 200, 703, 468, 649, 54, 580, 1730, 433, 1031, 3114]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v713 : PLift (checkEntries (2^17825) r713 = true) :=
  ⟨by decide +kernel⟩

def r714 : List ℕ := [1390, 42, 1143, 853, 807, 5266, 221, 115, 486, 218, 321, 383, 3419, 941, 100, 1862, 3339, 307, 280, 5042, 101, 619, 1147, 380, 1285]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v714 : PLift (checkEntries (2^17850) r714 = true) :=
  ⟨by decide +kernel⟩

def r715 : List ℕ := [446, 1376, 620, 2820, 1086, 353, 769, 1676, 2174, 426, 488, 939, 3592, 1649, 357, 220, 301, 3729, 285, 1201, 232, 222, 657, 17, 485]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v715 : PLift (checkEntries (2^17875) r715 = true) :=
  ⟨by decide +kernel⟩

def r716 : List ℕ := [432, 1479, 4539, 633, 2130, 1943, 2106, 597, 651, 522, 2040, 463, 3514, 146, 2647, 3457, 23, 275, 3192, 2009, 3497, 405, 1125, 1478, 1485]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v716 : PLift (checkEntries (2^17900) r716 = true) :=
  ⟨by decide +kernel⟩

def r717 : List ℕ := [2951, 496, 1113, 362, 3507, 112, 101, 94, 448, 6, 2643, 1279, 547, 618, 304, 2599, 2075, 814, 809, 3234, 375, 138, 926, 110, 2108]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v717 : PLift (checkEntries (2^17925) r717 = true) :=
  ⟨by decide +kernel⟩

def r718 : List ℕ := [821, 512, 140, 93, 902, 450, 1685, 1738, 1878, 577, 2561, 2991, 263, 3764, 304, 6, 53, 490, 410, 642, 610, 168, 78, 2686, 670]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v718 : PLift (checkEntries (2^17950) r718 = true) :=
  ⟨by decide +kernel⟩

def r719 : List ℕ := [270, 1406, 201, 21, 573, 243, 1052, 482, 1602, 0, 1481, 5, 1201, 102, 612, 121, 20, 2121, 442, 1622, 994, 5, 261, 441, 242]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v719 : PLift (checkEntries (2^17975) r719 = true) :=
  ⟨by decide +kernel⟩

def r720 : List ℕ := [330, 2150, 7, 1083, 3868, 1747, 583, 369, 143, 172, 1454, 339, 570, 29, 201, 2552, 76, 985, 2366, 1101, 202, 1175, 183, 196, 4580]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v720 : PLift (checkEntries (2^18000) r720 = true) :=
  ⟨by decide +kernel⟩

def r721 : List ℕ := [2355, 163, 470, 941, 198, 1156, 1872, 651, 271, 1075, 200, 2843, 465, 2046, 357, 2, 890, 1808, 445, 252, 2402, 613, 2593, 1728, 563]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v721 : PLift (checkEntries (2^18025) r721 = true) :=
  ⟨by decide +kernel⟩

def r722 : List ℕ := [1350, 967, 536, 527, 857, 3623, 1558, 2137, 1470, 759, 637, 316, 2698, 247, 793, 593, 4100, 285, 390, 1510, 134, 665, 482, 832, 428]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v722 : PLift (checkEntries (2^18050) r722 = true) :=
  ⟨by decide +kernel⟩

def r723 : List ℕ := [111, 1142, 104, 800, 92, 2244, 1637, 174, 530, 839, 2905, 60, 2565, 1479, 1884, 126, 5311, 202, 924, 1352, 673, 686, 222, 10, 909]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v723 : PLift (checkEntries (2^18075) r723 = true) :=
  ⟨by decide +kernel⟩

def r724 : List ℕ := [2664, 630, 1369, 3032, 376, 349, 1344, 1052, 1041, 340, 114, 2106, 143, 1317, 933, 140, 380, 1062, 520, 657, 201, 428, 290, 2859, 2355]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v724 : PLift (checkEntries (2^18100) r724 = true) :=
  ⟨by decide +kernel⟩

def r725 : List ℕ := [2644, 1655, 4879, 576, 413, 870, 54, 2192, 1261, 1562, 409, 2224, 419, 203, 1742, 1794, 1242, 28, 927, 269, 1964, 151, 549, 111, 531]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v725 : PLift (checkEntries (2^18125) r725 = true) :=
  ⟨by decide +kernel⟩

def r726 : List ℕ := [270, 174, 408, 2658, 96, 533, 910, 2008, 633, 1194, 517, 1141, 207, 3244, 5362, 418, 48, 872, 365, 221, 216, 3065, 1159, 1221, 739]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v726 : PLift (checkEntries (2^18150) r726 = true) :=
  ⟨by decide +kernel⟩

def r727 : List ℕ := [2530, 993, 883, 889, 2580, 1865, 506, 1744, 72, 2902, 2407, 393, 43, 535, 2979, 1945, 709, 96, 595, 639, 1980, 776, 949, 1013, 362]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v727 : PLift (checkEntries (2^18175) r727 = true) :=
  ⟨by decide +kernel⟩

def r728 : List ℕ := [2179, 1448, 812, 1603, 1455, 929, 1241, 440, 4158, 2437, 648, 1088, 1031, 442, 2354, 276, 2845, 1214, 1534, 517, 2147, 2084, 1323, 347, 1084]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v728 : PLift (checkEntries (2^18200) r728 = true) :=
  ⟨by decide +kernel⟩

def r729 : List ℕ := [1342, 537, 274, 1418, 436, 107, 1299, 995, 1859, 46, 700, 270, 90, 640, 450, 15, 241, 1230, 487, 2406, 1325, 498, 1131, 2270, 2601]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v729 : PLift (checkEntries (2^18225) r729 = true) :=
  ⟨by decide +kernel⟩

def r730 : List ℕ := [1202, 358, 397, 1163, 168, 634, 3087, 497, 461, 569, 941, 573, 555, 652, 140, 287, 3236, 599, 624, 1061, 393, 817, 2536, 728, 471]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v730 : PLift (checkEntries (2^18250) r730 = true) :=
  ⟨by decide +kernel⟩

def r731 : List ℕ := [10, 944, 524, 882, 256, 2077, 1441, 69, 469, 762, 1092, 1744, 355, 1645, 906, 1602, 141, 2772, 586, 1522, 332, 842, 281, 570, 3072]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v731 : PLift (checkEntries (2^18275) r731 = true) :=
  ⟨by decide +kernel⟩

def r732 : List ℕ := [1524, 634, 548, 1184, 1801, 948, 974, 702, 411, 78, 324, 385, 99, 2740, 1218, 1790, 790, 21, 926, 724, 1811, 2538, 2975, 12, 927]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v732 : PLift (checkEntries (2^18300) r732 = true) :=
  ⟨by decide +kernel⟩

def r733 : List ℕ := [509, 804, 1301, 1475, 29, 3628, 709, 513, 217, 134, 970, 331, 303, 1650, 2030, 2263, 50, 431, 465, 690, 830, 1553, 1780, 564, 3637]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v733 : PLift (checkEntries (2^18325) r733 = true) :=
  ⟨by decide +kernel⟩

def r734 : List ℕ := [1331, 0, 894, 1165, 22, 808, 2467, 1051, 338, 1088, 771, 747, 1369, 1094, 1213, 550, 195, 545, 409, 98, 622, 551, 1191, 3223, 30]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v734 : PLift (checkEntries (2^18350) r734 = true) :=
  ⟨by decide +kernel⟩

def r735 : List ℕ := [290, 959, 1013, 1544, 381, 417, 351, 1565, 365, 469, 107, 990, 2821, 790, 70, 1428, 686, 3101, 156, 1547, 1767, 855, 1246, 3409, 301]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v735 : PLift (checkEntries (2^18375) r735 = true) :=
  ⟨by decide +kernel⟩

def r736 : List ℕ := [428, 630, 85, 530, 1296, 257, 429, 2243, 187, 2520, 436, 348, 43, 623, 189, 825, 837, 291, 144, 784, 433, 943, 2514, 372, 846]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v736 : PLift (checkEntries (2^18400) r736 = true) :=
  ⟨by decide +kernel⟩

def r737 : List ℕ := [3806, 1158, 663, 761, 1562, 45, 0, 1832, 686, 514, 1551, 647, 281, 1697, 1247, 101, 72, 369, 65, 988, 581, 747, 2557, 16, 2495]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v737 : PLift (checkEntries (2^18425) r737 = true) :=
  ⟨by decide +kernel⟩

def r738 : List ℕ := [268, 91, 94, 813, 1008, 22, 740, 1363, 6, 2446, 930, 214, 45, 1684, 1133, 2031, 487, 1225, 726, 499, 2219, 850, 2659, 845, 2241]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v738 : PLift (checkEntries (2^18450) r738 = true) :=
  ⟨by decide +kernel⟩

def r739 : List ℕ := [1175, 1019, 178, 2087, 64, 1724, 528, 1342, 2317, 577, 680, 2646, 817, 438, 2228, 548, 43, 141, 407, 651, 2555, 574, 2832, 762, 24]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v739 : PLift (checkEntries (2^18475) r739 = true) :=
  ⟨by decide +kernel⟩

def r740 : List ℕ := [3362, 2046, 2522, 665, 171, 357, 1219, 3372, 158, 1375, 3439, 250, 968, 2889, 1739, 683, 444, 193, 1321, 805, 517, 986, 491, 498, 754]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v740 : PLift (checkEntries (2^18500) r740 = true) :=
  ⟨by decide +kernel⟩

def r741 : List ℕ := [655, 3802, 1542, 1149, 2580, 24, 436, 192, 2428, 131, 2285, 2067, 558, 1541, 167, 2, 628, 1087, 2740, 1340, 1072, 291, 577, 699, 567]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v741 : PLift (checkEntries (2^18525) r741 = true) :=
  ⟨by decide +kernel⟩

def r742 : List ℕ := [766, 1724, 256, 302, 1046, 3041, 2311, 2000, 825, 647, 1597, 590, 1654, 611, 998, 113, 1246, 1082, 157, 3422, 3665, 35, 538, 57, 151]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v742 : PLift (checkEntries (2^18550) r742 = true) :=
  ⟨by decide +kernel⟩

def r743 : List ℕ := [19, 3244, 494, 2345, 1240, 608, 1570, 198, 1380, 647, 174, 610, 1049, 909, 1346, 1336, 208, 407, 1552, 130, 1061, 941, 293, 1234, 1855]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v743 : PLift (checkEntries (2^18575) r743 = true) :=
  ⟨by decide +kernel⟩

def r744 : List ℕ := [34, 3127, 1399, 1704, 154, 1482, 335, 100, 525, 2475, 1245, 710, 645, 496, 276, 76, 991, 836, 761, 155, 1740, 2629, 2250, 212, 1296]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v744 : PLift (checkEntries (2^18600) r744 = true) :=
  ⟨by decide +kernel⟩

def r745 : List ℕ := [3110, 1335, 2273, 1341, 1202, 878, 1272, 205, 716, 1351, 649, 1423, 1291, 911, 1228, 840, 772, 203, 260, 194, 473, 737, 963, 350, 786]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v745 : PLift (checkEntries (2^18625) r745 = true) :=
  ⟨by decide +kernel⟩

def r746 : List ℕ := [819, 1305, 146, 102, 352, 2171, 3697, 387, 3283, 361, 1285, 1397, 1426, 486, 1006, 59, 544, 14, 1049, 2310, 422, 1514, 1615, 1278, 572]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v746 : PLift (checkEntries (2^18650) r746 = true) :=
  ⟨by decide +kernel⟩

def r747 : List ℕ := [139, 520, 438, 22, 71, 1410, 99, 1113, 64, 372, 738, 1117, 230, 76, 30, 106, 1029, 526, 804, 351, 1437, 132, 2420, 528, 1488]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v747 : PLift (checkEntries (2^18675) r747 = true) :=
  ⟨by decide +kernel⟩

def r748 : List ℕ := [74, 212, 272, 5588, 798, 3016, 2941, 416, 968, 246, 701, 752, 231, 490, 970, 85, 1873, 4235, 232, 358, 4476, 216, 1285, 255, 2829]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v748 : PLift (checkEntries (2^18700) r748 = true) :=
  ⟨by decide +kernel⟩

def r749 : List ℕ := [369, 1453, 1827, 64, 257, 579, 2494, 1501, 2214, 331, 503, 272, 1905, 552, 572, 1191, 2252, 48, 130, 862, 291, 175, 974, 568, 2159]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v749 : PLift (checkEntries (2^18725) r749 = true) :=
  ⟨by decide +kernel⟩

def r750 : List ℕ := [544, 22, 59, 1760, 226, 32, 144, 1110, 389, 433, 4395, 33, 777, 329, 635, 1430, 702, 35, 1099, 1883, 86, 1657, 1984, 1438, 3101]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v750 : PLift (checkEntries (2^18750) r750 = true) :=
  ⟨by decide +kernel⟩

def r751 : List ℕ := [1043, 468, 574, 1358, 334, 722, 143, 355, 638, 231, 55, 1334, 1430, 362, 1293, 233, 1144, 116, 3, 2288, 2201, 1206, 144, 441, 1183]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v751 : PLift (checkEntries (2^18775) r751 = true) :=
  ⟨by decide +kernel⟩

def r752 : List ℕ := [1601, 2121, 805, 489, 587, 1025, 945, 1021, 1970, 855, 425, 369, 3037, 247, 473, 211, 153, 900, 859, 178, 0, 1414, 533, 98, 2159]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v752 : PLift (checkEntries (2^18800) r752 = true) :=
  ⟨by decide +kernel⟩

def r753 : List ℕ := [0, 292, 1415, 517, 722, 709, 1708, 1943, 1551, 238, 270, 656, 2272, 321, 4839, 456, 444, 70, 919, 1304, 485, 2699, 863, 72, 251]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v753 : PLift (checkEntries (2^18825) r753 = true) :=
  ⟨by decide +kernel⟩

def r754 : List ℕ := [3414, 40, 2582, 1633, 979, 210, 416, 549, 4124, 1393, 406, 62, 2295, 17, 836, 422, 213, 3099, 361, 1357, 2348, 1093, 1045, 256, 615]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v754 : PLift (checkEntries (2^18850) r754 = true) :=
  ⟨by decide +kernel⟩

def r755 : List ℕ := [2922, 3017, 184, 885, 318, 576, 1771, 817, 628, 2170, 461, 1315, 477, 1917, 113, 291, 1326, 2418, 1254, 1323, 73, 1107, 1566, 89, 685]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v755 : PLift (checkEntries (2^18875) r755 = true) :=
  ⟨by decide +kernel⟩

def r756 : List ℕ := [899, 2351, 1965, 103, 1512, 834, 579, 231, 395, 3987, 780, 36, 304, 968, 740, 323, 802, 64, 1840, 665, 272, 534, 509, 477, 1672]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v756 : PLift (checkEntries (2^18900) r756 = true) :=
  ⟨by decide +kernel⟩

def r757 : List ℕ := [162, 79, 497, 1040, 91, 141, 330, 3057, 839, 1274, 315, 1060, 2257, 123, 667, 4122, 573, 2385, 504, 1053, 1637, 110, 233, 714, 1345]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v757 : PLift (checkEntries (2^18925) r757 = true) :=
  ⟨by decide +kernel⟩

def r758 : List ℕ := [1702, 1104, 733, 273, 79, 2059, 373, 7, 2130, 2496, 2797, 994, 2030, 2036, 1643, 1351, 956, 139, 919, 765, 2282, 86, 2330, 232, 1515]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v758 : PLift (checkEntries (2^18950) r758 = true) :=
  ⟨by decide +kernel⟩

def r759 : List ℕ := [428, 341, 705, 363, 2553, 2073, 237, 167, 929, 9, 2235, 361, 99, 961, 366, 1342, 709, 905, 1642, 1115, 196, 1344, 100, 785, 1257]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v759 : PLift (checkEntries (2^18975) r759 = true) :=
  ⟨by decide +kernel⟩

def r760 : List ℕ := [1333, 783, 911, 755, 245, 296, 18, 505, 262, 178, 1662, 1677, 631, 22, 1183, 390, 177, 1449, 595, 1380, 37, 246, 492, 1445, 71]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v760 : PLift (checkEntries (2^19000) r760 = true) :=
  ⟨by decide +kernel⟩

def r761 : List ℕ := [369, 93, 981, 189, 583, 1278, 150, 94, 1780, 213, 398, 1669, 1145, 1625, 11, 2, 43, 1946, 739, 242, 798, 889, 2160, 60, 213]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v761 : PLift (checkEntries (2^19025) r761 = true) :=
  ⟨by decide +kernel⟩

def r762 : List ℕ := [3609, 3491, 31, 1046, 7, 735, 103, 3023, 2629, 1220, 1067, 292, 2980, 2635, 3945, 866, 968, 1552, 354, 8, 213, 532, 176, 2329, 146]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v762 : PLift (checkEntries (2^19050) r762 = true) :=
  ⟨by decide +kernel⟩

def r763 : List ℕ := [1069, 457, 951, 1543, 1036, 3449, 194, 3813, 788, 3809, 1242, 72, 113, 805, 576, 453, 303, 62, 3120, 2500, 2361, 3270, 534, 237, 1021]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v763 : PLift (checkEntries (2^19075) r763 = true) :=
  ⟨by decide +kernel⟩

def r764 : List ℕ := [56, 407, 579, 513, 989, 105, 171, 1797, 686, 916, 1200, 1412, 3783, 705, 2234, 1565, 1437, 845, 320, 742, 917, 434, 70, 1327, 1307]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v764 : PLift (checkEntries (2^19100) r764 = true) :=
  ⟨by decide +kernel⟩

def r765 : List ℕ := [4390, 558, 640, 1423, 59, 571, 669, 245, 789, 850, 1198, 805, 269, 1085, 77, 184, 1316, 2204, 3155, 2160, 3087, 1433, 1158, 2064, 177]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v765 : PLift (checkEntries (2^19125) r765 = true) :=
  ⟨by decide +kernel⟩

def r766 : List ℕ := [1805, 369, 526, 3264, 643, 2430, 507, 565, 639, 159, 1862, 1700, 959, 29, 641, 42, 611, 1689, 2131, 163, 561, 1113, 1170, 2123, 513]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v766 : PLift (checkEntries (2^19150) r766 = true) :=
  ⟨by decide +kernel⟩

def r767 : List ℕ := [307, 1675, 41, 779, 436, 745, 890, 2127, 727, 2390, 840, 159, 628, 2699, 1425, 485, 182, 2015, 824, 407, 133, 965, 874, 1117, 258]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v767 : PLift (checkEntries (2^19175) r767 = true) :=
  ⟨by decide +kernel⟩

def r768 : List ℕ := [1389, 219, 3190, 756, 2672, 87, 1256, 465, 361, 0, 4733, 89, 1671, 96, 766, 451, 1955, 1827, 606, 706, 1754, 1409, 1833, 2399, 3964]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v768 : PLift (checkEntries (2^19200) r768 = true) :=
  ⟨by decide +kernel⟩

def r769 : List ℕ := [1713, 720, 294, 166, 53, 1251, 582, 898, 4081, 179, 339, 117, 793, 307, 5169, 1100, 669, 185, 794, 495, 3977, 1076, 780, 85, 981]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v769 : PLift (checkEntries (2^19225) r769 = true) :=
  ⟨by decide +kernel⟩

def r770 : List ℕ := [2979, 3266, 316, 2289, 326, 1475, 651, 172, 2298, 214, 1580, 87, 184, 1415, 825, 992, 691, 2163, 126, 67, 2034, 368, 586, 617, 328]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v770 : PLift (checkEntries (2^19250) r770 = true) :=
  ⟨by decide +kernel⟩

def r771 : List ℕ := [578, 170, 322, 936, 41, 250, 49, 126, 1265, 2386, 3305, 1365, 90, 718, 359, 233, 899, 54, 507, 436, 2165, 1639, 716, 317, 175]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v771 : PLift (checkEntries (2^19275) r771 = true) :=
  ⟨by decide +kernel⟩

def r772 : List ℕ := [330, 104, 3150, 1241, 2213, 1304, 964, 574, 2604, 761, 1272, 2074, 585, 684, 2144, 414, 795, 1687, 306, 213, 677, 1695, 1128, 3925, 84]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v772 : PLift (checkEntries (2^19300) r772 = true) :=
  ⟨by decide +kernel⟩

def r773 : List ℕ := [1516, 432, 1177, 1237, 893, 219, 854, 931, 5000, 644, 751, 552, 223, 1114, 788, 1175, 508, 441, 1631, 0, 299, 2741, 510, 1436, 60]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v773 : PLift (checkEntries (2^19325) r773 = true) :=
  ⟨by decide +kernel⟩

def r774 : List ℕ := [1374, 3695, 3489, 797, 957, 140, 4183, 2897, 3243, 148, 1768, 484, 239, 778, 1412, 47, 1028, 1372, 1763, 41, 1423, 324, 797, 2382, 1764]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v774 : PLift (checkEntries (2^19350) r774 = true) :=
  ⟨by decide +kernel⟩

def r775 : List ℕ := [1994, 492, 2387, 286, 2336, 11, 1674, 95, 3503, 263, 663, 78, 2479, 351, 1923, 57, 754, 1635, 1432, 874, 1474, 764, 160, 3000, 261]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v775 : PLift (checkEntries (2^19375) r775 = true) :=
  ⟨by decide +kernel⟩

def r776 : List ℕ := [1692, 1416, 172, 2564, 729, 1565, 256, 1412, 913, 11, 810, 479, 997, 664, 1111, 1539, 4703, 2557, 251, 126, 2755, 1627, 2026, 913, 1162]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v776 : PLift (checkEntries (2^19400) r776 = true) :=
  ⟨by decide +kernel⟩

def r777 : List ℕ := [234, 2209, 5003, 1490, 1182, 209, 3048, 469, 773, 347, 474, 665, 1030, 2020, 1347, 924, 1903, 159, 502, 225, 1448, 4178, 1846, 1764, 183]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v777 : PLift (checkEntries (2^19425) r777 = true) :=
  ⟨by decide +kernel⟩

def r778 : List ℕ := [227, 135, 2365, 987, 1625, 224, 645, 2580, 180, 1059, 1435, 3860, 171, 367, 1009, 562, 2434, 2181, 915, 1408, 2402, 961, 355, 966, 1020]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v778 : PLift (checkEntries (2^19450) r778 = true) :=
  ⟨by decide +kernel⟩

def r779 : List ℕ := [424, 2576, 366, 994, 700, 3006, 656, 1657, 196, 471, 1701, 2118, 1169, 1310, 57, 640, 1521, 1449, 398, 268, 311, 416, 3229, 3928, 599]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v779 : PLift (checkEntries (2^19475) r779 = true) :=
  ⟨by decide +kernel⟩

def r780 : List ℕ := [95, 4813, 237, 390, 1670, 971, 985, 207, 1817, 324, 306, 4032, 2768, 161, 1733, 627, 1269, 2462, 616, 3461, 160, 549, 624, 2353, 494]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v780 : PLift (checkEntries (2^19500) r780 = true) :=
  ⟨by decide +kernel⟩

def r781 : List ℕ := [0, 685, 3, 4722, 62, 1563, 172, 767, 130, 167, 834, 375, 10, 774, 1785, 2, 21, 692, 903, 623, 28, 3370, 93, 703, 185]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v781 : PLift (checkEntries (2^19525) r781 = true) :=
  ⟨by decide +kernel⟩

def r782 : List ℕ := [1003, 438, 1417, 220, 473, 46, 1447, 168, 1926, 2407, 5707, 1607, 1810, 446, 1317, 1923, 23, 1400, 141, 111, 169, 97, 574, 1046, 158]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v782 : PLift (checkEntries (2^19550) r782 = true) :=
  ⟨by decide +kernel⟩

def r783 : List ℕ := [1713, 41, 518, 429, 2576, 2499, 688, 603, 892, 253, 576, 1091, 1349, 4620, 1644, 1321, 1030, 1576, 2157, 1956, 460, 49, 4447, 151, 154]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v783 : PLift (checkEntries (2^19575) r783 = true) :=
  ⟨by decide +kernel⟩

def r784 : List ℕ := [1313, 4181, 340, 665, 762, 205, 21, 1188, 3143, 1045, 474, 2727, 23, 2392, 557, 711, 3038, 1431, 125, 811, 4035, 494, 167, 647, 2093]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v784 : PLift (checkEntries (2^19600) r784 = true) :=
  ⟨by decide +kernel⟩

def r785 : List ℕ := [2601, 17, 228, 3058, 858, 384, 877, 449, 241, 1745, 860, 16, 790, 1784, 728, 1282, 52, 1292, 2697, 4317, 185, 2879, 241, 1468, 4018]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v785 : PLift (checkEntries (2^19625) r785 = true) :=
  ⟨by decide +kernel⟩

def r786 : List ℕ := [272, 474, 108, 570, 791, 776, 13, 3371, 145, 736, 914, 301, 14, 1036, 1467, 1263, 285, 359, 582, 642, 810, 382, 271, 651, 929]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v786 : PLift (checkEntries (2^19650) r786 = true) :=
  ⟨by decide +kernel⟩

def r787 : List ℕ := [643, 1904, 462, 351, 828, 2471, 1132, 116, 2145, 334, 2969, 2065, 624, 259, 5028, 2832, 2783, 944, 1310, 634, 1207, 24, 4738, 1265, 917]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v787 : PLift (checkEntries (2^19675) r787 = true) :=
  ⟨by decide +kernel⟩

def r788 : List ℕ := [3653, 1493, 440, 44, 761, 1377, 1918, 407, 442, 554, 28, 75, 344, 409, 473, 2229, 306, 3285, 764, 846, 2547, 1336, 354, 1236, 234]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v788 : PLift (checkEntries (2^19700) r788 = true) :=
  ⟨by decide +kernel⟩

def r789 : List ℕ := [848, 319, 187, 1261, 397, 1785, 1158, 1927, 19, 801, 1718, 464, 103, 978, 1017, 494, 609, 4254, 193, 141, 535, 33, 906, 533, 320]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v789 : PLift (checkEntries (2^19725) r789 = true) :=
  ⟨by decide +kernel⟩

def r790 : List ℕ := [1144, 281, 126, 92, 1605, 358, 518, 1210, 449, 1521, 2011, 1243, 251, 2226, 134, 783, 258, 1851, 700, 528, 3993, 68, 1390, 158, 2252]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v790 : PLift (checkEntries (2^19750) r790 = true) :=
  ⟨by decide +kernel⟩

def r791 : List ℕ := [673, 145, 2093, 592, 646, 713, 2326, 1180, 469, 104, 4713, 39, 1211, 3228, 678, 772, 1801, 268, 814, 77, 3215, 2063, 1993, 324, 327]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v791 : PLift (checkEntries (2^19775) r791 = true) :=
  ⟨by decide +kernel⟩

def r792 : List ℕ := [2268, 4235, 111, 1743, 78, 195, 515, 1469, 231, 1367, 486, 588, 99, 82, 1562, 504, 170, 5064, 1102, 613, 732, 856, 750, 478, 176]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v792 : PLift (checkEntries (2^19800) r792 = true) :=
  ⟨by decide +kernel⟩

def r793 : List ℕ := [4507, 1604, 557, 699, 3400, 274, 350, 16, 308, 371, 1310, 634, 1278, 3356, 131, 328, 2809, 1018, 1039, 890, 3817, 297, 620, 358, 1264]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v793 : PLift (checkEntries (2^19825) r793 = true) :=
  ⟨by decide +kernel⟩

def r794 : List ℕ := [93, 5112, 1833, 1104, 40, 55, 2413, 535, 1696, 594, 1902, 1292, 195, 169, 785, 1442, 469, 121, 306, 460, 92, 249, 225, 5206, 3100]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v794 : PLift (checkEntries (2^19850) r794 = true) :=
  ⟨by decide +kernel⟩

def r795 : List ℕ := [3929, 619, 5378, 873, 1227, 359, 1560, 549, 709, 935, 26, 863, 114, 1435, 224, 451, 100, 67, 13, 230, 1251, 1223, 749, 3373, 560]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v795 : PLift (checkEntries (2^19875) r795 = true) :=
  ⟨by decide +kernel⟩

def r796 : List ℕ := [72, 2734, 335, 371, 1952, 1802, 46, 920, 2084, 110, 124, 2329, 318, 131, 172, 180, 535, 1317, 61, 694, 460, 164, 1624, 2177, 2773]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v796 : PLift (checkEntries (2^19900) r796 = true) :=
  ⟨by decide +kernel⟩

def r797 : List ℕ := [244, 40, 1926, 623, 602, 491, 469, 273, 1708, 447, 3678, 111, 1323, 3375, 868, 3763, 1407, 470, 3698, 2087, 814, 3216, 208, 131, 626]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v797 : PLift (checkEntries (2^19925) r797 = true) :=
  ⟨by decide +kernel⟩

def r798 : List ℕ := [1886, 3634, 1505, 209, 1158, 3205, 188, 1773, 1441, 1563, 572, 513, 704, 3898, 45, 3933, 1314, 280, 150, 1112, 1085, 896, 1392, 2834, 456]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v798 : PLift (checkEntries (2^19950) r798 = true) :=
  ⟨by decide +kernel⟩

def r799 : List ℕ := [16, 207, 258, 316, 324, 356, 206, 710, 188, 814, 310, 501, 161, 1232, 426, 49, 2001, 891, 1192, 70, 2739, 66, 1106, 1819, 78]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v799 : PLift (checkEntries (2^19975) r799 = true) :=
  ⟨by decide +kernel⟩

def r800 : List ℕ := [385, 232, 488, 1484, 754, 670, 530, 1256, 2643, 1455, 87, 242, 532, 2149, 638, 1178, 94, 520, 2746, 2164, 198, 732, 999, 0, 746]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v800 : PLift (checkEntries (2^20000) r800 = true) :=
  ⟨by decide +kernel⟩

def r801 : List ℕ := [1794, 3397, 2813, 1160, 184, 2632, 568, 1554, 920, 28, 307, 32, 4300, 517, 37, 2, 919, 826, 460, 1208, 665, 1667, 626, 738, 14]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v801 : PLift (checkEntries (2^20025) r801 = true) :=
  ⟨by decide +kernel⟩

def r802 : List ℕ := [586, 1475, 292, 1386, 256, 1027, 80, 369, 3012, 2221, 332, 1029, 1516, 371, 917, 485, 717, 499, 1736, 2294, 454, 443, 1130, 2816, 948]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v802 : PLift (checkEntries (2^20050) r802 = true) :=
  ⟨by decide +kernel⟩

def r803 : List ℕ := [2861, 86, 982, 273, 1073, 1137, 593, 1829, 1333, 1208, 658, 99, 16, 22, 375, 252, 437, 2181, 284, 1653, 1993, 153, 397, 164, 1794]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v803 : PLift (checkEntries (2^20075) r803 = true) :=
  ⟨by decide +kernel⟩

def r804 : List ℕ := [123, 1755, 515, 2291, 38, 1177, 931, 344, 492, 3139, 442, 676, 1247, 183, 1701, 1178, 134, 298, 151, 1510, 9, 1150, 1016, 267, 73]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v804 : PLift (checkEntries (2^20100) r804 = true) :=
  ⟨by decide +kernel⟩

def r805 : List ℕ := [195, 640, 427, 739, 441, 1899, 98, 1202, 878, 851, 707, 247, 887, 214, 2706, 856, 1373, 156, 261, 163, 38, 991, 122, 375, 1152]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v805 : PLift (checkEntries (2^20125) r805 = true) :=
  ⟨by decide +kernel⟩

def r806 : List ℕ := [165, 855, 3797, 344, 394, 3670, 420, 1109, 3620, 2179, 1374, 86, 1739, 613, 603, 466, 1907, 1360, 1776, 3663, 1168, 69, 4160, 392, 938]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v806 : PLift (checkEntries (2^20150) r806 = true) :=
  ⟨by decide +kernel⟩

def r807 : List ℕ := [4579, 542, 1143, 2008, 996, 232, 564, 352, 424, 332, 60, 234, 1870, 1382, 5075, 334, 151, 1294, 103, 2192, 700, 770, 1095, 306, 476]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v807 : PLift (checkEntries (2^20175) r807 = true) :=
  ⟨by decide +kernel⟩

def r808 : List ℕ := [2331, 942, 302, 253, 1383, 0, 808, 930, 1523, 757, 131, 1336, 3024, 299, 1378, 4096, 4417, 559, 3012, 895, 710, 1394, 1259, 1078, 448]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v808 : PLift (checkEntries (2^20200) r808 = true) :=
  ⟨by decide +kernel⟩

def r809 : List ℕ := [4292, 3303, 503, 190, 771, 429, 559, 2072, 3208, 829, 322, 753, 10, 122, 2180, 5154, 205, 943, 1274, 1725, 1123, 1456, 153, 884, 836]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v809 : PLift (checkEntries (2^20225) r809 = true) :=
  ⟨by decide +kernel⟩

def r810 : List ℕ := [1742, 124, 3395, 3830, 4317, 683, 10, 415, 72, 1146, 411, 552, 586, 49, 218, 442, 1216, 743, 3561, 772, 325, 991, 1075, 405, 1195]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v810 : PLift (checkEntries (2^20250) r810 = true) :=
  ⟨by decide +kernel⟩

def r811 : List ℕ := [876, 242, 3022, 2550, 2280, 271, 1578, 1222, 1132, 765, 91, 820, 4338, 1475, 291, 243, 1520, 3705, 105, 72, 3140, 2083, 275, 627, 892]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v811 : PLift (checkEntries (2^20275) r811 = true) :=
  ⟨by decide +kernel⟩

def r812 : List ℕ := [691, 2703, 3256, 3682, 164, 814, 1022, 1484, 905, 696, 845, 1231, 259, 6, 795, 1066, 1875, 1513, 366, 1479, 1960, 384, 837, 164, 470]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v812 : PLift (checkEntries (2^20300) r812 = true) :=
  ⟨by decide +kernel⟩

def r813 : List ℕ := [243, 1693, 1449, 838, 166, 162, 806, 1778, 1578, 4751, 1535, 512, 419, 246, 398, 748, 1399, 296, 895, 1291, 1012, 658, 1343, 581, 344]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v813 : PLift (checkEntries (2^20325) r813 = true) :=
  ⟨by decide +kernel⟩

def r814 : List ℕ := [197, 192, 967, 1875, 762, 631, 614, 40, 77, 1059, 1008, 1620, 2431, 280, 1843, 788, 481, 1267, 75, 674, 31, 1487, 208, 186, 1280]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v814 : PLift (checkEntries (2^20350) r814 = true) :=
  ⟨by decide +kernel⟩

def r815 : List ℕ := [4647, 1032, 126, 1717, 380, 343, 371, 1859, 1524, 497, 352, 344, 1816, 2562, 509, 113, 1840, 444, 1243, 460, 720, 500, 111, 1461, 1245]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v815 : PLift (checkEntries (2^20375) r815 = true) :=
  ⟨by decide +kernel⟩

def r816 : List ℕ := [633, 395, 785, 824, 1799, 426, 15, 46, 1493, 1934, 1387, 234, 960, 2092, 22, 3160, 63, 236, 306, 1112, 924, 148, 114, 399, 14]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v816 : PLift (checkEntries (2^20400) r816 = true) :=
  ⟨by decide +kernel⟩

def r817 : List ℕ := [2245, 578, 4050, 245, 1824, 111, 691, 1742, 3851, 332, 199, 505, 21, 1372, 3209, 3691, 1708, 281, 969, 785, 430, 1233, 118, 179, 1265]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v817 : PLift (checkEntries (2^20425) r817 = true) :=
  ⟨by decide +kernel⟩

def r818 : List ℕ := [256, 132, 111, 1626, 642, 52, 2943, 40, 113, 2496, 191, 289, 439, 586, 2086, 238, 709, 2285, 1320, 530, 301, 209, 79, 1319, 129]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v818 : PLift (checkEntries (2^20450) r818 = true) :=
  ⟨by decide +kernel⟩

def r819 : List ℕ := [3394, 497, 2490, 1956, 1715, 717, 225, 442, 788, 2420, 847, 584, 539, 245, 1115, 315, 164, 726, 541, 214, 537, 317, 13, 1147, 891]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v819 : PLift (checkEntries (2^20475) r819 = true) :=
  ⟨by decide +kernel⟩

def r820 : List ℕ := [1525, 474, 1044, 15, 377, 1515, 127, 1487, 735, 195, 226, 1553, 111, 685, 1630, 4543, 787, 1919, 2161, 966, 1349, 125, 4261, 1078, 957]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v820 : PLift (checkEntries (2^20500) r820 = true) :=
  ⟨by decide +kernel⟩

def r821 : List ℕ := [676, 162, 127, 1516, 3123, 915, 3850, 3625, 485, 262, 53, 292, 30, 73, 487, 2, 574, 15, 32, 734, 88, 1323, 1410, 66, 129]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v821 : PLift (checkEntries (2^20525) r821 = true) :=
  ⟨by decide +kernel⟩

def r822 : List ℕ := [168, 198, 960, 79, 779, 2995, 604, 395, 413, 81, 1837, 1108, 2744, 2584, 375, 442, 390, 243, 2106, 1039, 1309, 625, 648, 1015, 63]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v822 : PLift (checkEntries (2^20550) r822 = true) :=
  ⟨by decide +kernel⟩

def r823 : List ℕ := [590, 1277, 607, 139, 827, 69, 346, 434, 840, 429, 1093, 274, 148, 2445, 87, 431, 358, 51, 150, 249, 910, 433, 597, 1747, 470]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v823 : PLift (checkEntries (2^20575) r823 = true) :=
  ⟨by decide +kernel⟩

def r824 : List ℕ := [836, 381, 1096, 2375, 379, 2195, 1208, 331, 8, 324, 218, 911, 1413, 1364, 2100, 203, 2716, 885, 1909, 552, 294, 1454, 1978, 126, 786]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v824 : PLift (checkEntries (2^20600) r824 = true) :=
  ⟨by decide +kernel⟩

def r825 : List ℕ := [2023, 209, 56, 1191, 1592, 338, 2874, 2036, 962, 1738, 268, 401, 42, 620, 885, 229, 861, 177, 706, 264, 781, 1655, 1643, 451, 708]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v825 : PLift (checkEntries (2^20625) r825 = true) :=
  ⟨by decide +kernel⟩

def r826 : List ℕ := [1336, 371, 428, 355, 592, 467, 5844, 2375, 1009, 273, 1826, 1061, 169, 509, 2112, 1223, 564, 893, 3463, 511, 115, 2719, 63, 1246, 1293]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v826 : PLift (checkEntries (2^20650) r826 = true) :=
  ⟨by decide +kernel⟩

def r827 : List ℕ := [734, 2589, 3495, 793, 1558, 633, 386, 3035, 433, 1652, 223, 305, 707, 774, 435, 331, 427, 442, 1089, 200, 437, 696, 39, 463, 1491]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v827 : PLift (checkEntries (2^20675) r827 = true) :=
  ⟨by decide +kernel⟩

def r828 : List ℕ := [703, 2484, 698, 382, 616, 2512, 795, 2575, 1771, 2024, 227, 674, 248, 1043, 1209, 1005, 4393, 942, 1482, 1045, 719, 1159, 611, 1925, 674]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v828 : PLift (checkEntries (2^20700) r828 = true) :=
  ⟨by decide +kernel⟩

def r829 : List ℕ := [102, 512, 1428, 2300, 154, 417, 678, 1698, 3533, 781, 31, 1340, 90, 677, 3598, 116, 658, 377, 2827, 551, 632, 1203, 1322, 920, 549]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v829 : PLift (checkEntries (2^20725) r829 = true) :=
  ⟨by decide +kernel⟩

def r830 : List ℕ := [478, 1613, 1234, 101, 0, 58, 1775, 66, 36, 3802, 4962, 1448, 2236, 451, 689, 623, 70, 1094, 766, 343, 2254, 5176, 1054, 26, 768]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v830 : PLift (checkEntries (2^20750) r830 = true) :=
  ⟨by decide +kernel⟩

def r831 : List ℕ := [514, 157, 2300, 120, 28, 272, 1980, 430, 1877, 252, 731, 717, 355, 1967, 1568, 103, 863, 877, 633, 1785, 612, 2561, 2690, 1024, 531]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v831 : PLift (checkEntries (2^20775) r831 = true) :=
  ⟨by decide +kernel⟩

def r832 : List ℕ := [156, 223, 510, 2575, 99, 1201, 650, 199, 177, 1680, 169, 1695, 247, 1281, 179, 763, 403, 726, 113, 324, 1778, 90, 404, 228, 1809]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v832 : PLift (checkEntries (2^20800) r832 = true) :=
  ⟨by decide +kernel⟩

def r833 : List ℕ := [61, 2234, 4920, 1648, 858, 40, 2616, 1115, 89, 697, 1359, 45, 1173, 126, 541, 955, 591, 628, 913, 972, 207, 881, 159, 489, 846]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v833 : PLift (checkEntries (2^20825) r833 = true) :=
  ⟨by decide +kernel⟩

def r834 : List ℕ := [293, 524, 3542, 380, 243, 444, 621, 520, 757, 5025, 417, 270, 0, 3468, 4059, 2300, 2825, 82, 3811, 782, 1159, 1912, 254, 53, 186]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v834 : PLift (checkEntries (2^20850) r834 = true) :=
  ⟨by decide +kernel⟩

def r835 : List ℕ := [2368, 557, 3011, 26, 5748, 906, 542, 237, 339, 1748, 2573, 1167, 221, 203, 341, 4360, 1433, 726, 357, 2429, 228, 244, 1845, 728, 3615]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v835 : PLift (checkEntries (2^20875) r835 = true) :=
  ⟨by decide +kernel⟩

def r836 : List ℕ := [2191, 377, 718, 968, 808, 1525, 4011, 57, 2408, 259, 668, 1552, 2359, 2033, 2270, 167, 398, 828, 667, 1437, 300, 252, 1471, 1155, 214]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v836 : PLift (checkEntries (2^20900) r836 = true) :=
  ⟨by decide +kernel⟩

def r837 : List ℕ := [710, 2446, 2033, 7, 3469, 192, 705, 1127, 1565, 2283, 295, 403, 309, 609, 1144, 486, 183, 1212, 969, 1345, 978, 818, 1420, 390, 419]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v837 : PLift (checkEntries (2^20925) r837 = true) :=
  ⟨by decide +kernel⟩

def r838 : List ℕ := [710, 124, 72, 1920, 3632, 1033, 643, 3333, 405, 1742, 1016, 611, 230, 998, 839, 0, 291, 430, 1213, 639, 819, 1375, 293, 49, 1187]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v838 : PLift (checkEntries (2^20950) r838 = true) :=
  ⟨by decide +kernel⟩

def r839 : List ℕ := [467, 812, 627, 1087, 38, 1736, 30, 440, 763, 367, 40, 1378, 1323, 1052, 1515, 39, 2297, 396, 1085, 1278, 1294, 612, 227, 242, 2329]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v839 : PLift (checkEntries (2^20975) r839 = true) :=
  ⟨by decide +kernel⟩

def r840 : List ℕ := [2019, 2725, 744, 385, 126, 1680, 900, 1401, 993, 1062, 979, 1184, 612, 142, 312, 13, 88, 2654, 3019, 373, 8, 1405, 1347, 1389, 1149]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v840 : PLift (checkEntries (2^21000) r840 = true) :=
  ⟨by decide +kernel⟩

def r841 : List ℕ := [2006, 96, 2146, 3960, 1698, 5176, 61, 406, 2090, 101, 181, 39, 990, 1675, 1808, 2, 738, 1945, 422, 91, 676, 387, 1244, 2247, 497]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v841 : PLift (checkEntries (2^21025) r841 = true) :=
  ⟨by decide +kernel⟩

def r842 : List ℕ := [192, 148, 44, 2080, 595, 21, 1186, 12, 2797, 1446, 1839, 572, 888, 1900, 102, 58, 1841, 642, 358, 903, 688, 1363, 1518, 71, 591]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v842 : PLift (checkEntries (2^21050) r842 = true) :=
  ⟨by decide +kernel⟩

def r843 : List ℕ := [288, 1495, 27, 100, 3297, 629, 1869, 3247, 88, 14, 1930, 176, 915, 1808, 547, 451, 1282, 36, 135, 745, 1058, 196, 367, 314, 281]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v843 : PLift (checkEntries (2^21075) r843 = true) :=
  ⟨by decide +kernel⟩

def r844 : List ℕ := [270, 305, 1067, 4746, 371, 457, 437, 65, 1069, 156, 290, 1874, 1598, 4341, 247, 967, 585, 1680, 897, 61, 2480, 403, 2024, 1132, 115]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v844 : PLift (checkEntries (2^21100) r844 = true) :=
  ⟨by decide +kernel⟩

def r845 : List ℕ := [1113, 1746, 229, 223, 168, 234, 2857, 1620, 329, 225, 461, 2981, 1061, 307, 100, 188, 999, 360, 1528, 5112, 220, 60, 208, 411, 591]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v845 : PLift (checkEntries (2^21125) r845 = true) :=
  ⟨by decide +kernel⟩

def r846 : List ℕ := [115, 370, 1634, 827, 1041, 798, 2303, 1589, 1087, 282, 1097, 1470, 4301, 49, 375, 60, 54, 201, 1358, 1261, 1122, 1687, 316, 203, 740]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v846 : PLift (checkEntries (2^21150) r846 = true) :=
  ⟨by decide +kernel⟩

def r847 : List ℕ := [120, 178, 1688, 787, 1653, 2169, 1418, 972, 1690, 2874, 2603, 997, 505, 1550, 409, 4309, 3333, 136, 977, 3126, 523, 172, 30, 3717, 1364]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v847 : PLift (checkEntries (2^21175) r847 = true) :=
  ⟨by decide +kernel⟩

def r848 : List ℕ := [2042, 2961, 590, 2040, 960, 0, 1896, 1519, 332, 2184, 134, 464, 523, 1286, 230, 791, 181, 1486, 74, 1288, 648, 568, 1913, 28, 1686]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v848 : PLift (checkEntries (2^21200) r848 = true) :=
  ⟨by decide +kernel⟩

def r849 : List ℕ := [629, 326, 1203, 850, 891, 1318, 532, 1005, 2033, 1048, 888, 1319, 2558, 4274, 529, 82, 2278, 1098, 1438, 48, 994, 3292, 436, 56, 801]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v849 : PLift (checkEntries (2^21225) r849 = true) :=
  ⟨by decide +kernel⟩

def r850 : List ℕ := [563, 1536, 1888, 164, 394, 401, 1563, 930, 461, 1137, 571, 647, 1168, 421, 1988, 2130, 450, 3775, 798, 918, 2591, 1431, 126, 1059, 1118]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v850 : PLift (checkEntries (2^21250) r850 = true) :=
  ⟨by decide +kernel⟩

def r851 : List ℕ := [281, 1525, 980, 1096, 5097, 1827, 4222, 580, 884, 1102, 1523, 367, 2171, 870, 689, 1042, 58, 323, 3, 1214, 952, 234, 883, 210, 396]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v851 : PLift (checkEntries (2^21275) r851 = true) :=
  ⟨by decide +kernel⟩

def r852 : List ℕ := [243, 980, 4344, 932, 250, 345, 110, 1104, 306, 1085, 2597, 597, 2075, 663, 396, 866, 596, 2364, 953, 1472, 137, 867, 441, 634, 283]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v852 : PLift (checkEntries (2^21300) r852 = true) :=
  ⟨by decide +kernel⟩

def r853 : List ℕ := [23, 3623, 87, 2116, 2203, 920, 2327, 281, 1287, 598, 862, 345, 57, 308, 845, 51, 36, 3743, 575, 12, 520, 154, 631, 909, 598]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v853 : PLift (checkEntries (2^21325) r853 = true) :=
  ⟨by decide +kernel⟩

def r854 : List ℕ := [396, 2843, 919, 996, 695, 1570, 1673, 5418, 3088, 2588, 495, 699, 2573, 761, 3735, 414, 669, 861, 95, 229, 968, 3571, 1030, 935, 1163]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v854 : PLift (checkEntries (2^21350) r854 = true) :=
  ⟨by decide +kernel⟩

def r855 : List ℕ := [231, 1821, 313, 410, 4, 1518, 1056, 539, 4693, 2638, 887, 737, 1057, 1005, 267, 590, 1179, 207, 837, 56, 715, 2157, 959, 63, 2266]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v855 : PLift (checkEntries (2^21375) r855 = true) :=
  ⟨by decide +kernel⟩

def r856 : List ℕ := [5969, 2139, 187, 236, 1751, 223, 96, 762, 949, 420, 852, 246, 1589, 119, 2164, 361, 424, 903, 199, 581, 1544, 139, 133, 373, 191]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v856 : PLift (checkEntries (2^21400) r856 = true) :=
  ⟨by decide +kernel⟩

def r857 : List ℕ := [2838, 282, 989, 1316, 1655, 53, 258, 1138, 861, 1275, 574, 123, 982, 203, 863, 729, 333, 634, 800, 878, 44, 113, 462, 4339, 1629]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v857 : PLift (checkEntries (2^21425) r857 = true) :=
  ⟨by decide +kernel⟩

def r858 : List ℕ := [319, 1242, 114, 29, 4, 2844, 349, 391, 1468, 2481, 2219, 3628, 115, 719, 164, 1575, 474, 197, 56, 249, 1468, 355, 211, 1049, 1611]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v858 : PLift (checkEntries (2^21450) r858 = true) :=
  ⟨by decide +kernel⟩

def r859 : List ℕ := [73, 4156, 16, 1405, 29, 1287, 396, 38, 902, 1229, 1887, 1240, 2945, 937, 445, 1917, 3617, 2313, 1403, 1649, 2167, 824, 135, 4398, 1241]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v859 : PLift (checkEntries (2^21475) r859 = true) :=
  ⟨by decide +kernel⟩

def r860 : List ℕ := [1987, 1025, 103, 137, 125, 1729, 1318, 1725, 1761, 622, 628, 876, 752, 48, 2171, 1711, 1278, 832, 60, 1246, 2173, 1619, 3619, 1284, 1764]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v860 : PLift (checkEntries (2^21500) r860 = true) :=
  ⟨by decide +kernel⟩

def r861 : List ℕ := [2800, 1498, 217, 88, 1796, 2625, 2285, 1204, 1223, 192, 462, 1428, 2937, 1704, 1238, 2, 1573, 135, 450, 749, 1115, 687, 1516, 481, 1478]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v861 : PLift (checkEntries (2^21525) r861 = true) :=
  ⟨by decide +kernel⟩

def r862 : List ℕ := [1007, 337, 157, 38, 1759, 89, 3138, 27, 2909, 23, 1969, 1844, 1200, 3452, 4164, 1892, 269, 1576, 879, 1352, 3143, 1190, 159, 352, 1566]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v862 : PLift (checkEntries (2^21550) r862 = true) :=
  ⟨by decide +kernel⟩

def r863 : List ℕ := [684, 1454, 2065, 404, 812, 1437, 723, 48, 2139, 15, 878, 124, 2323, 5252, 896, 1500, 1861, 942, 150, 474, 80, 30, 317, 1032, 1413]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v863 : PLift (checkEntries (2^21575) r863 = true) :=
  ⟨by decide +kernel⟩

def r864 : List ℕ := [2372, 336, 2013, 65, 795, 129, 1522, 2176, 1581, 982, 415, 909, 439, 2380, 527, 2997, 731, 609, 2650, 2778, 528, 1720, 733, 2452, 624]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v864 : PLift (checkEntries (2^21600) r864 = true) :=
  ⟨by decide +kernel⟩

def r865 : List ℕ := [3281, 38, 4511, 288, 2531, 576, 1155, 730, 1717, 5561, 2164, 287, 3332, 892, 295, 156, 531, 1616, 75, 1886, 4912, 248, 2570, 365, 420]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v865 : PLift (checkEntries (2^21625) r865 = true) :=
  ⟨by decide +kernel⟩

def r866 : List ℕ := [253, 18, 201, 886, 198, 1688, 2715, 1045, 228, 125, 944, 1814, 388, 325, 802, 532, 1219, 854, 13, 748, 125, 2682, 1220, 1958, 797]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v866 : PLift (checkEntries (2^21650) r866 = true) :=
  ⟨by decide +kernel⟩

def r867 : List ℕ := [986, 334, 4983, 963, 852, 2318, 1227, 1044, 885, 209, 607, 65, 1360, 379, 571, 211, 336, 249, 1353, 1566, 505, 213, 62, 3079, 700]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v867 : PLift (checkEntries (2^21675) r867 = true) :=
  ⟨by decide +kernel⟩

def r868 : List ℕ := [554, 1125, 3059, 1606, 179, 502, 1644, 176, 694, 23, 576, 569, 1231, 40, 2636, 51, 295, 28, 385, 1624, 850, 3569, 1789, 89, 1478]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v868 : PLift (checkEntries (2^21700) r868 = true) :=
  ⟨by decide +kernel⟩

def r869 : List ℕ := [1242, 1560, 875, 117, 1066, 1829, 2671, 377, 2490, 153, 2409, 136, 192, 253, 3265, 219, 261, 1274, 522, 1406, 492, 892, 2947, 1288, 223]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v869 : PLift (checkEntries (2^21725) r869 = true) :=
  ⟨by decide +kernel⟩

def r870 : List ℕ := [646, 95, 133, 424, 670, 915, 1010, 67, 3046, 112, 541, 504, 939, 3952, 3709, 3421, 317, 854, 1668, 3067, 1173, 759, 2606, 250, 395]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v870 : PLift (checkEntries (2^21750) r870 = true) :=
  ⟨by decide +kernel⟩

def r871 : List ℕ := [132, 1361, 1033, 1649, 198, 94, 134, 338, 23, 1027, 2269, 387, 336, 54, 302, 88, 143, 427, 171, 2202, 150, 160, 3265, 574, 467]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v871 : PLift (checkEntries (2^21775) r871 = true) :=
  ⟨by decide +kernel⟩

def r872 : List ℕ := [1568, 748, 1150, 1640, 1251, 1046, 3245, 38, 173, 342, 3378, 13, 476, 1204, 1592, 2304, 1111, 609, 54, 0, 2159, 112, 4122, 2531, 6516]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v872 : PLift (checkEntries (2^21800) r872 = true) :=
  ⟨by decide +kernel⟩

def r873 : List ℕ := [4104, 2066, 339, 839, 2146, 1158, 1812, 1003, 823, 2106, 212, 168, 19, 1444, 48, 148, 1431, 344, 583, 3882, 1059, 1467, 702, 1089, 531]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v873 : PLift (checkEntries (2^21825) r873 = true) :=
  ⟨by decide +kernel⟩

def r874 : List ℕ := [282, 1321, 250, 21, 212, 267, 666, 1304, 288, 23, 247, 1490, 420, 1722, 810, 1176, 1122, 833, 421, 58, 3250, 769, 3847, 1267, 829]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v874 : PLift (checkEntries (2^21850) r874 = true) :=
  ⟨by decide +kernel⟩

def r875 : List ℕ := [2932, 924, 1118, 1896, 554, 1842, 317, 2642, 776, 2276, 73, 252, 857, 1777, 894, 690, 389, 670, 4248, 1004, 1333, 4362, 2311, 29, 465]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v875 : PLift (checkEntries (2^21875) r875 = true) :=
  ⟨by decide +kernel⟩

def r876 : List ℕ := [350, 1589, 1002, 2285, 20, 193, 1192, 1545, 1198, 931, 1303, 358, 3282, 887, 2826, 2064, 2470, 4000, 1669, 888, 132, 4667, 700, 1689, 849]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v876 : PLift (checkEntries (2^21900) r876 = true) :=
  ⟨by decide +kernel⟩

def r877 : List ℕ := [147, 103, 21, 2394, 1184, 265, 1058, 1703, 524, 269, 1070, 418, 66, 532, 789, 498, 1082, 255, 979, 286, 1048, 768, 1066, 1385, 1555]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v877 : PLift (checkEntries (2^21925) r877 = true) :=
  ⟨by decide +kernel⟩

def r878 : List ℕ := [124, 362, 291, 307, 432, 92, 1483, 527, 2434, 1115, 97, 823, 258, 75, 2347, 1411, 1183, 30, 3234, 3682, 1658, 100, 1274, 156, 202]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v878 : PLift (checkEntries (2^21950) r878 = true) :=
  ⟨by decide +kernel⟩

def r879 : List ℕ := [1491, 3056, 1799, 921, 91, 1561, 871, 2417, 2029, 73, 1385, 1117, 1889, 47, 1736, 164, 2221, 1578, 148, 689, 266, 53, 1051, 1139, 95]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v879 : PLift (checkEntries (2^21975) r879 = true) :=
  ⟨by decide +kernel⟩

def r880 : List ℕ := [1304, 2082, 1812, 271, 1343, 4724, 1040, 873, 387, 99, 2453, 1885, 240, 607, 85, 134, 155, 207, 1268, 1052, 1247, 118, 792, 1106, 476]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v880 : PLift (checkEntries (2^22000) r880 = true) :=
  ⟨by decide +kernel⟩

def r881 : List ℕ := [346, 829, 3, 1196, 97, 870, 177, 5656, 244, 195, 216, 565, 1102, 86, 1816, 2, 345, 1404, 120, 2152, 956, 569, 949, 689, 845]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v881 : PLift (checkEntries (2^22025) r881 = true) :=
  ⟨by decide +kernel⟩

def r882 : List ℕ := [2477, 1704, 474, 643, 815, 1953, 656, 946, 808, 1698, 65, 370, 317, 3207, 868, 266, 720, 94, 1728, 622, 824, 4249, 362, 309, 732]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v882 : PLift (checkEntries (2^22050) r882 = true) :=
  ⟨by decide +kernel⟩

def r883 : List ℕ := [2392, 2716, 2663, 1601, 1469, 1291, 1652, 149, 153, 776, 1032, 570, 653, 82, 1599, 1479, 1730, 119, 506, 167, 1295, 346, 304, 352, 4218]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v883 : PLift (checkEntries (2^22075) r883 = true) :=
  ⟨by decide +kernel⟩

def r884 : List ℕ := [3143, 965, 2474, 2368, 138, 2199, 31, 1860, 2957, 1294, 139, 298, 1671, 243, 1504, 1051, 376, 1512, 297, 2263, 1517, 1488, 1653, 2121, 178]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v884 : PLift (checkEntries (2^22100) r884 = true) :=
  ⟨by decide +kernel⟩

def r885 : List ℕ := [163, 393, 96, 411, 507, 1193, 445, 220, 6152, 202, 3324, 403, 289, 222, 1688, 1191, 551, 851, 2597, 271, 128, 688, 247, 638, 3678]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v885 : PLift (checkEntries (2^22125) r885 = true) :=
  ⟨by decide +kernel⟩

def r886 : List ℕ := [173, 872, 690, 234, 177, 145, 2163, 2077, 76, 382, 2697, 3996, 1498, 171, 2458, 1057, 1521, 608, 2342, 1105, 490, 5, 1221, 475, 670]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v886 : PLift (checkEntries (2^22150) r886 = true) :=
  ⟨by decide +kernel⟩

def r887 : List ℕ := [1390, 420, 1331, 3029, 505, 2550, 578, 903, 4, 1706, 2556, 1771, 633, 142, 378, 98, 468, 2070, 719, 551, 113, 324, 1979, 3073, 95]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v887 : PLift (checkEntries (2^22175) r887 = true) :=
  ⟨by decide +kernel⟩

def r888 : List ℕ := [552, 166, 181, 1174, 1367, 353, 486, 14, 525, 230, 896, 1748, 3378, 4625, 756, 1616, 1303, 197, 2347, 61, 73, 760, 967, 15, 207]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v888 : PLift (checkEntries (2^22200) r888 = true) :=
  ⟨by decide +kernel⟩

def r889 : List ℕ := [1104, 1851, 784, 792, 17, 606, 551, 1579, 791, 141, 1728, 608, 1679, 3422, 1488, 143, 815, 2087, 1161, 350, 3107, 1041, 3967, 511, 2002]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v889 : PLift (checkEntries (2^22225) r889 = true) :=
  ⟨by decide +kernel⟩

def r890 : List ℕ := [351, 1031, 364, 803, 512, 76, 775, 1307, 17, 1426, 244, 1125, 166, 993, 170, 517, 1473, 382, 4617, 585, 503, 217, 921, 1488, 1515]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v890 : PLift (checkEntries (2^22250) r890 = true) :=
  ⟨by decide +kernel⟩

def r891 : List ℕ := [154, 254, 131, 4627, 2261, 368, 121, 2209, 186, 2250, 47, 1223, 656, 1248, 1132, 1144, 778, 5514, 1866, 87, 237, 2203, 1476, 710, 3898]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v891 : PLift (checkEntries (2^22275) r891 = true) :=
  ⟨by decide +kernel⟩

def r892 : List ℕ := [519, 823, 1695, 4811, 275, 265, 46, 1615, 35, 91, 200, 3424, 619, 2027, 1942, 1048, 848, 1461, 99, 754, 4821, 932, 153, 58, 170]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v892 : PLift (checkEntries (2^22300) r892 = true) :=
  ⟨by decide +kernel⟩

def r893 : List ℕ := [573, 1990, 786, 1366, 760, 356, 667, 1600, 277, 2198, 88, 71, 3347, 1068, 431, 693, 1649, 1347, 147, 1258, 561, 2322, 1484, 748, 403]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v893 : PLift (checkEntries (2^22325) r893 = true) :=
  ⟨by decide +kernel⟩

def r894 : List ℕ := [1076, 35, 692, 1180, 1086, 1459, 254, 1990, 244, 1228, 32, 1021, 519, 418, 574, 413, 1457, 1509, 484, 1174, 26, 1008, 2752, 445, 181]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v894 : PLift (checkEntries (2^22350) r894 = true) :=
  ⟨by decide +kernel⟩

def r895 : List ℕ := [878, 70, 1391, 0, 413, 999, 1521, 1051, 144, 2380, 2100, 307, 699, 1210, 662, 103, 522, 293, 1310, 1581, 43, 1456, 3140, 903, 437]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v895 : PLift (checkEntries (2^22375) r895 = true) :=
  ⟨by decide +kernel⟩

def r896 : List ℕ := [2435, 1983, 3530, 13, 331, 2419, 558, 913, 970, 51, 1113, 348, 425, 5631, 40, 3217, 4261, 3140, 499, 92, 315, 1120, 2284, 4084, 480]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v896 : PLift (checkEntries (2^22400) r896 = true) :=
  ⟨by decide +kernel⟩

def r897 : List ℕ := [817, 1105, 137, 168, 352, 510, 393, 302, 2636, 51, 1403, 2460, 1899, 222, 1343, 490, 1145, 4296, 156, 163, 1452, 234, 62, 595, 158]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v897 : PLift (checkEntries (2^22425) r897 = true) :=
  ⟨by decide +kernel⟩

def r898 : List ℕ := [2235, 1702, 1314, 1277, 128, 622, 388, 2853, 1880, 3718, 171, 371, 3528, 1439, 218, 804, 276, 2542, 2155, 223, 399, 1691, 3699, 2544, 775]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v898 : PLift (checkEntries (2^22450) r898 = true) :=
  ⟨by decide +kernel⟩

def r899 : List ℕ := [104, 2022, 305, 313, 1323, 1113, 1472, 24, 5502, 1476, 101, 2386, 719, 46, 887, 1053, 1594, 1837, 2100, 900, 851, 921, 3521, 846, 2467]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v899 : PLift (checkEntries (2^22475) r899 = true) :=
  ⟨by decide +kernel⟩

def r900 : List ℕ := [748, 896, 910, 856, 460, 1343, 688, 188, 1162, 69, 5188, 1456, 45, 25, 514, 204, 1691, 1767, 1685, 1081, 516, 336, 436, 38, 717]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v900 : PLift (checkEntries (2^22500) r900 = true) :=
  ⟨by decide +kernel⟩

def r901 : List ℕ := [292, 1303, 58, 701, 1944, 153, 1176, 1287, 2338, 1059, 164, 48, 1410, 1919, 1871, 2, 3018, 1395, 914, 373, 1027, 2555, 1508, 2364, 200]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v901 : PLift (checkEntries (2^22525) r901 = true) :=
  ⟨by decide +kernel⟩

def r902 : List ℕ := [2766, 159, 820, 506, 206, 761, 764, 361, 647, 4137, 603, 1188, 450, 1117, 1802, 965, 391, 272, 1104, 26, 1673, 1197, 271, 1604, 277]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v902 : PLift (checkEntries (2^22550) r902 = true) :=
  ⟨by decide +kernel⟩

def r903 : List ℕ := [495, 161, 1775, 2036, 168, 525, 111, 834, 1107, 672, 855, 3377, 1051, 1915, 562, 2608, 206, 834, 103, 73, 563, 1385, 11, 488, 3163]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v903 : PLift (checkEntries (2^22575) r903 = true) :=
  ⟨by decide +kernel⟩

def r904 : List ℕ := [2502, 604, 996, 191, 582, 320, 949, 1831, 211, 0, 221, 289, 98, 158, 1228, 2430, 2134, 372, 2482, 320, 843, 2074, 5, 471, 1717]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v904 : PLift (checkEntries (2^22600) r904 = true) :=
  ⟨by decide +kernel⟩

def r905 : List ℕ := [491, 2494, 396, 59, 3520, 363, 1670, 23, 1120, 385, 497, 990, 2586, 1150, 4440, 849, 293, 1456, 4054, 2542, 706, 814, 199, 1059, 420]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v905 : PLift (checkEntries (2^22625) r905 = true) :=
  ⟨by decide +kernel⟩

def r906 : List ℕ := [425, 134, 816, 2487, 910, 651, 50, 207, 2453, 1662, 12, 1097, 127, 209, 642, 619, 3319, 811, 368, 1957, 115, 624, 4104, 1336, 588]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v906 : PLift (checkEntries (2^22650) r906 = true) :=
  ⟨by decide +kernel⟩

def r907 : List ℕ := [2255, 36, 837, 3781, 1833, 16, 1092, 640, 1127, 415, 703, 1356, 841, 803, 1116, 480, 115, 216, 201, 6735, 529, 1957, 1265, 218, 2404]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v907 : PLift (checkEntries (2^22675) r907 = true) :=
  ⟨by decide +kernel⟩

def r908 : List ℕ := [2105, 3096, 101, 1698, 1174, 391, 481, 493, 749, 1519, 147, 166, 1142, 1484, 1364, 626, 1813, 7, 639, 2335, 1532, 453, 2589, 1628, 941]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v908 : PLift (checkEntries (2^22700) r908 = true) :=
  ⟨by decide +kernel⟩

def r909 : List ℕ := [279, 294, 498, 1415, 400, 840, 222, 780, 2761, 433, 141, 2787, 4, 181, 3677, 241, 551, 250, 2956, 3427, 1226, 828, 418, 252, 2474]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v909 : PLift (checkEntries (2^22725) r909 = true) :=
  ⟨by decide +kernel⟩

def r910 : List ℕ := [1357, 513, 1397, 1212, 757, 462, 270, 1772, 244, 731, 585, 366, 239, 773, 1516, 733, 863, 1476, 4, 123, 1293, 1638, 988, 4662, 674]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v910 : PLift (checkEntries (2^22750) r910 = true) :=
  ⟨by decide +kernel⟩

def r911 : List ℕ := [643, 140, 746, 61, 2771, 592, 476, 488, 440, 295, 498, 5973, 92, 1221, 1738, 310, 249, 191, 639, 2049, 142, 295, 3067, 23, 266]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v911 : PLift (checkEntries (2^22775) r911 = true) :=
  ⟨by decide +kernel⟩

def r912 : List ℕ := [225, 922, 711, 4258, 1785, 836, 321, 94, 580, 879, 2717, 265, 869, 1403, 3387, 2838, 936, 1450, 317, 1155, 122, 10, 2027, 964, 206]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v912 : PLift (checkEntries (2^22800) r912 = true) :=
  ⟨by decide +kernel⟩

def r913 : List ℕ := [335, 551, 1008, 975, 453, 1470, 563, 1384, 1165, 853, 974, 28, 1688, 1170, 658, 4309, 837, 713, 1327, 2532, 735, 602, 1714, 1897, 1630]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v913 : PLift (checkEntries (2^22825) r913 = true) :=
  ⟨by decide +kernel⟩

def r914 : List ℕ := [3238, 400, 302, 2851, 2245, 925, 229, 4978, 694, 729, 2482, 3016, 2351, 25, 2112, 1761, 1298, 87, 143, 318, 610, 1321, 240, 1599, 473]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v914 : PLift (checkEntries (2^22850) r914 = true) :=
  ⟨by decide +kernel⟩

def r915 : List ℕ := [691, 511, 1219, 859, 3213, 1132, 459, 2020, 1026, 1634, 1318, 187, 1911, 19, 3402, 10, 2024, 948, 1166, 2539, 781, 1530, 770, 3010, 179]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v915 : PLift (checkEntries (2^22875) r915 = true) :=
  ⟨by decide +kernel⟩

def r916 : List ℕ := [1291, 783, 110, 1395, 494, 610, 2373, 539, 921, 297, 684, 638, 1270, 1436, 1004, 253, 2676, 876, 1895, 5267, 348, 861, 391, 470, 64]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v916 : PLift (checkEntries (2^22900) r916 = true) :=
  ⟨by decide +kernel⟩

def r917 : List ℕ := [682, 379, 915, 0, 170, 2094, 2873, 319, 774, 664, 1372, 546, 196, 1268, 3032, 2359, 29, 241, 61, 687, 2824, 661, 907, 1020, 111]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v917 : PLift (checkEntries (2^22925) r917 = true) :=
  ⟨by decide +kernel⟩

def r918 : List ℕ := [3119, 837, 3352, 1561, 200, 3636, 225, 1646, 1020, 844, 930, 1429, 654, 224, 1355, 2252, 2977, 413, 308, 637, 1189, 201, 121, 669, 1516]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v918 : PLift (checkEntries (2^22950) r918 = true) :=
  ⟨by decide +kernel⟩

def r919 : List ℕ := [399, 2097, 1268, 717, 208, 129, 2040, 2464, 847, 866, 2029, 1370, 1652, 365, 348, 1064, 900, 601, 1621, 5524, 1890, 439, 2412, 636, 721]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v919 : PLift (checkEntries (2^22975) r919 = true) :=
  ⟨by decide +kernel⟩

def r920 : List ℕ := [4343, 800, 2059, 1210, 5205, 625, 671, 467, 510, 98, 916, 1688, 2901, 391, 1171, 760, 918, 334, 1493, 20, 85, 404, 520, 840, 402]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v920 : PLift (checkEntries (2^23000) r920 = true) :=
  ⟨by decide +kernel⟩

def r921 : List ℕ := [655, 108, 350, 1020, 148, 2481, 1052, 2605, 438, 1278, 1521, 590, 272, 1830, 2733, 2, 789, 309, 679, 297, 337, 3581, 824, 311, 387]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v921 : PLift (checkEntries (2^23025) r921 = true) :=
  ⟨by decide +kernel⟩

def r922 : List ℕ := [655, 2738, 1116, 3421, 2073, 1163, 283, 57, 1310, 1569, 1305, 1273, 602, 838, 156, 257, 1155, 548, 272, 1728, 586, 341, 1695, 369, 388]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v922 : PLift (checkEntries (2^23050) r922 = true) :=
  ⟨by decide +kernel⟩

def r923 : List ℕ := [4883, 219, 993, 202, 254, 1171, 1300, 1424, 428, 1094, 2988, 1780, 310, 35, 20, 1973, 3433, 547, 429, 815, 370, 5572, 1077, 684, 1406]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v923 : PLift (checkEntries (2^23075) r923 = true) :=
  ⟨by decide +kernel⟩

def r924 : List ℕ := [756, 1047, 3237, 2658, 2322, 1387, 1607, 1022, 90, 1268, 1496, 2339, 147, 7, 2442, 291, 70, 189, 413, 8, 1752, 293, 814, 1851, 414]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v924 : PLift (checkEntries (2^23100) r924 = true) :=
  ⟨by decide +kernel⟩

def r925 : List ℕ := [269, 382, 1562, 3433, 228, 4505, 412, 39, 1440, 542, 923, 1607, 2406, 4679, 928, 158, 211, 532, 373, 2946, 154, 1126, 148, 125, 1749]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v925 : PLift (checkEntries (2^23125) r925 = true) :=
  ⟨by decide +kernel⟩

def r926 : List ℕ := [941, 26, 1699, 1834, 641, 734, 1029, 409, 2497, 89, 1296, 1810, 551, 1121, 3226, 765, 656, 277, 1202, 117, 300, 2419, 579, 1119, 990]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v926 : PLift (checkEntries (2^23150) r926 = true) :=
  ⟨by decide +kernel⟩

def r927 : List ℕ := [979, 665, 99, 1444, 290, 1511, 1048, 279, 101, 994, 3391, 178, 164, 271, 2897, 897, 65, 799, 1128, 279, 1182, 94, 1179, 1468, 155]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v927 : PLift (checkEntries (2^23175) r927 = true) :=
  ⟨by decide +kernel⟩

def r928 : List ℕ := [331, 980, 1243, 356, 2244, 1365, 1906, 982, 12, 1198, 315, 318, 969, 377, 425, 98, 1877, 85, 1432, 913, 55, 280, 1174, 499, 6373]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v928 : PLift (checkEntries (2^23200) r928 = true) :=
  ⟨by decide +kernel⟩

def r929 : List ℕ := [844, 259, 565, 890, 775, 2127, 2663, 450, 212, 328, 2051, 429, 1427, 369, 77, 1210, 256, 525, 368, 1076, 676, 1531, 258, 228, 1219]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v929 : PLift (checkEntries (2^23225) r929 = true) :=
  ⟨by decide +kernel⟩

def r930 : List ℕ := [547, 1862, 3692, 167, 1083, 1153, 918, 1310, 449, 403, 417, 163, 380, 337, 15, 735, 189, 1728, 69, 339, 141, 947, 78, 1502, 2625]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v930 : PLift (checkEntries (2^23250) r930 = true) :=
  ⟨by decide +kernel⟩

def r931 : List ℕ := [1464, 31, 20, 1865, 312, 1261, 50, 446, 1627, 72, 114, 2210, 600, 801, 847, 502, 146, 80, 3452, 895, 849, 2023, 1659, 454, 1101]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v931 : PLift (checkEntries (2^23275) r931 = true) :=
  ⟨by decide +kernel⟩

def r932 : List ℕ := [45, 626, 1218, 1455, 109, 1175, 2138, 1000, 136, 1421, 154, 77, 3346, 276, 253, 1031, 336, 561, 1798, 278, 225, 171, 1745, 2161, 808]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v932 : PLift (checkEntries (2^23300) r932 = true) :=
  ⟨by decide +kernel⟩

def r933 : List ℕ := [301, 892, 160, 107, 438, 1816, 238, 644, 390, 3493, 640, 1386, 1233, 169, 1418, 599, 1196, 258, 133, 1090, 238, 2789, 87, 96, 910]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v933 : PLift (checkEntries (2^23325) r933 = true) :=
  ⟨by decide +kernel⟩

def r934 : List ℕ := [5526, 397, 519, 1451, 648, 912, 2757, 465, 521, 558, 167, 83, 2967, 2017, 844, 685, 658, 7, 326, 1416, 1639, 159, 540, 646, 327]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v934 : PLift (checkEntries (2^23350) r934 = true) :=
  ⟨by decide +kernel⟩

def r935 : List ℕ := [946, 1837, 1247, 486, 1633, 1368, 1182, 853, 2580, 685, 806, 2604, 1184, 227, 76, 505, 1103, 965, 70, 496, 3091, 1071, 685, 1035, 3213]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v935 : PLift (checkEntries (2^23375) r935 = true) :=
  ⟨by decide +kernel⟩

def r936 : List ℕ := [1853, 5993, 1303, 282, 1098, 2916, 603, 2254, 482, 420, 699, 2215, 233, 1126, 213, 432, 217, 407, 264, 890, 1497, 82, 962, 1997, 942]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v936 : PLift (checkEntries (2^23400) r936 = true) :=
  ⟨by decide +kernel⟩

def r937 : List ℕ := [1725, 15, 1176, 56, 299, 350, 949, 891, 1688, 147, 301, 555, 2322, 6479, 828, 2628, 222, 62, 1735, 483, 499, 5856, 1009, 1359, 271]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v937 : PLift (checkEntries (2^23425) r937 = true) :=
  ⟨by decide +kernel⟩

def r938 : List ℕ := [348, 1734, 29, 118, 425, 304, 3235, 908, 1100, 120, 1168, 1281, 688, 389, 1064, 122, 1004, 2528, 150, 524, 292, 656, 1100, 2504, 3990]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v938 : PLift (checkEntries (2^23450) r938 = true) :=
  ⟨by decide +kernel⟩

def r939 : List ℕ := [961, 1170, 1235, 192, 992, 99, 1656, 1172, 1314, 32, 3142, 761, 873, 197, 1168, 2262, 2022, 1764, 583, 1273, 407, 141, 134, 3187, 168]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v939 : PLift (checkEntries (2^23475) r939 = true) :=
  ⟨by decide +kernel⟩

def r940 : List ℕ := [1137, 1246, 293, 257, 2245, 545, 262, 496, 865, 715, 580, 213, 521, 1230, 508, 157, 2788, 55, 829, 7, 1012, 294, 586, 2756, 377]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v940 : PLift (checkEntries (2^23500) r940 = true) :=
  ⟨by decide +kernel⟩

def r941 : List ℕ := [1310, 2806, 347, 947, 3307, 1895, 968, 408, 111, 2094, 479, 598, 13, 1981, 2388, 2, 1231, 1559, 4759, 500, 1342, 1890, 524, 482, 1576]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v941 : PLift (checkEntries (2^23525) r941 = true) :=
  ⟨by decide +kernel⟩

def r942 : List ℕ := [939, 1161, 197, 3629, 559, 157, 1446, 1163, 761, 936, 392, 2609, 550, 742, 382, 472, 393, 223, 27, 2296, 1704, 1162, 1744, 592, 172]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v942 : PLift (checkEntries (2^23550) r942 = true) :=
  ⟨by decide +kernel⟩

def r943 : List ℕ := [447, 1102, 1283, 698, 3268, 2073, 134, 3377, 3853, 524, 573, 727, 477, 2477, 173, 1158, 621, 1653, 2362, 800, 877, 1143, 304, 1588, 787]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v943 : PLift (checkEntries (2^23575) r943 = true) :=
  ⟨by decide +kernel⟩

def r944 : List ℕ := [312, 3339, 257, 3459, 83, 2373, 329, 929, 572, 1281, 569, 3601, 49, 4148, 517, 2042, 1253, 2964, 589, 145, 465, 572, 1644, 588, 26]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v944 : PLift (checkEntries (2^23600) r944 = true) :=
  ⟨by decide +kernel⟩

def r945 : List ℕ := [218, 467, 583, 564, 4724, 2570, 1533, 48, 2739, 107, 455, 1419, 628, 190, 2181, 2476, 1132, 1953, 393, 704, 1319, 1791, 244, 10, 640]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v945 : PLift (checkEntries (2^23625) r945 = true) :=
  ⟨by decide +kernel⟩

def r946 : List ℕ := [270, 1502, 416, 491, 260, 2239, 289, 3817, 5, 3187, 348, 135, 439, 375, 1425, 842, 1733, 503, 3980, 3344, 639, 606, 1453, 278, 1065]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v946 : PLift (checkEntries (2^23650) r946 = true) :=
  ⟨by decide +kernel⟩

def r947 : List ℕ := [2178, 366, 200, 191, 159, 1128, 924, 587, 2620, 3733, 2197, 263, 384, 1144, 217, 235, 3769, 2590, 805, 882, 356, 511, 2324, 209, 1232]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v947 : PLift (checkEntries (2^23675) r947 = true) :=
  ⟨by decide +kernel⟩

def r948 : List ℕ := [3733, 1074, 432, 853, 1685, 3002, 109, 221, 1438, 455, 672, 100, 2550, 2561, 548, 2853, 213, 137, 52, 605, 2492, 767, 754, 3541, 280]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v948 : PLift (checkEntries (2^23700) r948 = true) :=
  ⟨by decide +kernel⟩

def r949 : List ℕ := [326, 4608, 345, 1587, 1750, 1763, 445, 11, 353, 1636, 2331, 463, 2685, 13, 83, 43, 2834, 1331, 1930, 192, 1259, 4107, 4326, 1110, 3028]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v949 : PLift (checkEntries (2^23725) r949 = true) :=
  ⟨by decide +kernel⟩

def r950 : List ℕ := [1433, 3503, 1584, 1237, 754, 203, 332, 2942, 365, 151, 2288, 2417, 325, 202, 430, 163, 248, 256, 777, 16, 1485, 648, 1174, 3121, 198]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v950 : PLift (checkEntries (2^23750) r950 = true) :=
  ⟨by decide +kernel⟩

def r951 : List ℕ := [18, 1287, 40, 426, 747, 903, 47, 1820, 2532, 103, 341, 905, 573, 916, 29, 1354, 440, 93, 3, 227, 1656, 562, 5049, 393, 641]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v951 : PLift (checkEntries (2^23775) r951 = true) :=
  ⟨by decide +kernel⟩

def r952 : List ℕ := [3309, 153, 28, 2418, 917, 144, 4001, 1106, 590, 2043, 386, 211, 286, 35, 1357, 834, 179, 548, 538, 423, 6120, 2267, 848, 129, 5133]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v952 : PLift (checkEntries (2^23800) r952 = true) :=
  ⟨by decide +kernel⟩

def r953 : List ℕ := [353, 1112, 36, 2468, 2001, 2260, 45, 1668, 108, 1270, 85, 432, 104, 210, 640, 1378, 1199, 2141, 242, 21, 496, 686, 682, 62, 3053]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v953 : PLift (checkEntries (2^23825) r953 = true) :=
  ⟨by decide +kernel⟩

def r954 : List ℕ := [2977, 842, 437, 484, 218, 700, 335, 907, 15, 227, 2473, 318, 261, 952, 151, 922, 130, 830, 219, 163, 259, 97, 312, 109, 515]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v954 : PLift (checkEntries (2^23850) r954 = true) :=
  ⟨by decide +kernel⟩

def r955 : List ℕ := [1409, 946, 926, 307, 1900, 1734, 659, 861, 1819, 98, 106, 1824, 1368, 2541, 185, 2192, 656, 1272, 245, 895, 339, 2688, 718, 1262, 229]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v955 : PLift (checkEntries (2^23875) r955 = true) :=
  ⟨by decide +kernel⟩

def r956 : List ℕ := [904, 418, 968, 488, 1403, 998, 934, 1435, 278, 209, 1063, 1167, 1767, 53, 2615, 725, 334, 593, 1756, 327, 149, 153, 1199, 4903, 2735]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v956 : PLift (checkEntries (2^23900) r956 = true) :=
  ⟨by decide +kernel⟩

def r957 : List ℕ := [24, 372, 4789, 1661, 1678, 736, 698, 992, 217, 140, 809, 4623, 299, 1105, 418, 142, 810, 2012, 673, 535, 914, 92, 567, 713, 534]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v957 : PLift (checkEntries (2^23925) r957 = true) :=
  ⟨by decide +kernel⟩

def r958 : List ℕ := [691, 3230, 1701, 104, 831, 2020, 783, 635, 508, 840, 914, 291, 881, 192, 90, 533, 254, 398, 1318, 5171, 91, 2167, 852, 11, 1249]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v958 : PLift (checkEntries (2^23950) r958 = true) :=
  ⟨by decide +kernel⟩

def r959 : List ℕ := [2505, 3817, 1609, 2349, 1853, 2008, 1412, 654, 751, 516, 1482, 334, 601, 2408, 495, 1651, 286, 843, 828, 1286, 2267, 262, 145, 155, 1190]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v959 : PLift (checkEntries (2^23975) r959 = true) :=
  ⟨by decide +kernel⟩

def r960 : List ℕ := [1193, 234, 507, 1091, 56, 2435, 1118, 205, 1602, 1979, 154, 3317, 495, 1195, 855, 3758, 4756, 343, 908, 1745, 1940, 275, 994, 217, 320]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v960 : PLift (checkEntries (2^24000) r960 = true) :=
  ⟨by decide +kernel⟩

def r961 : List ℕ := [11, 127, 1162, 1114, 2253, 662, 343, 128, 98, 1215, 1930, 1299, 344, 462, 329, 2, 576, 1461, 1562, 1409, 495, 2757, 196, 1345, 1476]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v961 : PLift (checkEntries (2^24025) r961 = true) :=
  ⟨by decide +kernel⟩

def r962 : List ℕ := [1420, 807, 813, 412, 42, 1482, 1758, 1814, 454, 0, 1397, 5, 592, 429, 2383, 266, 953, 4068, 679, 733, 18, 3153, 1507, 1353, 1661]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v962 : PLift (checkEntries (2^24050) r962 = true) :=
  ⟨by decide +kernel⟩

def r963 : List ℕ := [457, 984, 4898, 2195, 1923, 627, 6256, 3769, 1727, 878, 646, 612, 235, 131, 3497, 879, 21, 245, 447, 694, 223, 859, 23, 186, 124]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v963 : PLift (checkEntries (2^24075) r963 = true) :=
  ⟨by decide +kernel⟩

def r964 : List ℕ := [2389, 509, 370, 596, 1975, 539, 531, 197, 787, 1313, 275, 1642, 1236, 468, 3771, 1226, 491, 944, 1197, 899, 57, 385, 493, 416, 771]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v964 : PLift (checkEntries (2^24100) r964 = true) :=
  ⟨by decide +kernel⟩

def r965 : List ℕ := [1156, 575, 380, 1775, 2071, 237, 1939, 1279, 354, 299, 91, 812, 60, 3346, 870, 33, 2854, 2380, 495, 154, 1140, 180, 1042, 888, 571]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v965 : PLift (checkEntries (2^24125) r965 = true) :=
  ⟨by decide +kernel⟩

def r966 : List ℕ := [270, 615, 695, 1313, 1357, 1518, 2527, 1808, 1793, 450, 585, 19, 913, 189, 449, 907, 2576, 394, 13, 60, 661, 664, 163, 50, 2552]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v966 : PLift (checkEntries (2^24150) r966 = true) :=
  ⟨by decide +kernel⟩

def r967 : List ℕ := [62, 1519, 1730, 165, 867, 699, 1103, 2065, 709, 949, 1787, 53, 586, 1175, 769, 138, 2267, 2506, 1627, 261, 1097, 47, 142, 2501, 446]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v967 : PLift (checkEntries (2^24175) r967 = true) :=
  ⟨by decide +kernel⟩

def r968 : List ℕ := [3209, 505, 2458, 730, 385, 3918, 3127, 2219, 2019, 39, 992, 799, 767, 1700, 21, 1539, 1964, 2548, 635, 2528, 895, 295, 4425, 1226, 1305]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v968 : PLift (checkEntries (2^24200) r968 = true) :=
  ⟨by decide +kernel⟩

def r969 : List ℕ := [418, 501, 216, 689, 193, 1307, 62, 487, 732, 49, 904, 1741, 2194, 1409, 2079, 1156, 841, 2500, 170, 1083, 856, 188, 4219, 647, 1179]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v969 : PLift (checkEntries (2^24225) r969 = true) :=
  ⟨by decide +kernel⟩

def r970 : List ℕ := [949, 157, 142, 637, 2695, 277, 950, 2087, 930, 920, 1281, 123, 775, 566, 859, 227, 2427, 1302, 1023, 1498, 1480, 445, 920, 2582, 2881]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v970 : PLift (checkEntries (2^24250) r970 = true) :=
  ⟨by decide +kernel⟩

def r971 : List ℕ := [453, 1899, 544, 2056, 2584, 404, 230, 2437, 985, 4586, 442, 4632, 359, 1967, 630, 1319, 2647, 233, 1010, 500, 1463, 1325, 1658, 1290, 602]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v971 : PLift (checkEntries (2^24275) r971 = true) :=
  ⟨by decide +kernel⟩

def r972 : List ℕ := [798, 14, 993, 83, 3535, 2184, 1741, 167, 516, 23, 1328, 416, 47, 1084, 225, 135, 1668, 2228, 1264, 1625, 491, 282, 399, 1938, 76]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v972 : PLift (checkEntries (2^24300) r972 = true) :=
  ⟨by decide +kernel⟩

def r973 : List ℕ := [3459, 2858, 2534, 3807, 1195, 2555, 1623, 91, 643, 848, 6463, 30, 1675, 1279, 1132, 4001, 1941, 192, 135, 12, 9, 444, 1453, 2507, 215]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v973 : PLift (checkEntries (2^24325) r973 = true) :=
  ⟨by decide +kernel⟩

def r974 : List ℕ := [409, 36, 598, 580, 647, 727, 732, 386, 2410, 0, 3857, 729, 734, 380, 39, 1331, 133, 1834, 2110, 247, 41, 103, 348, 252, 421]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v974 : PLift (checkEntries (2^24350) r974 = true) :=
  ⟨by decide +kernel⟩

def r975 : List ℕ := [1065, 1030, 22, 323, 556, 3140, 360, 1822, 3801, 938, 339, 1693, 1256, 51, 749, 198, 2533, 887, 805, 268, 64, 2705, 1364, 511, 163]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v975 : PLift (checkEntries (2^24375) r975 = true) :=
  ⟨by decide +kernel⟩

def r976 : List ℕ := [660, 615, 372, 58, 427, 117, 489, 605, 1065, 271, 170, 232, 1019, 607, 432, 441, 3357, 1309, 97, 1636, 2709, 1246, 24, 390, 1646]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v976 : PLift (checkEntries (2^24400) r976 = true) :=
  ⟨by decide +kernel⟩

def r977 : List ℕ := [662, 365, 414, 752, 623, 645, 336, 56, 767, 379, 1253, 1163, 439, 613, 1413, 617, 454, 2155, 1607, 157, 150, 2512, 898, 1541, 1091]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v977 : PLift (checkEntries (2^24425) r977 = true) :=
  ⟨by decide +kernel⟩

def r978 : List ℕ := [159, 128, 99, 2192, 1774, 221, 882, 2325, 674, 3206, 218, 408, 625, 3241, 369, 2067, 914, 660, 236, 681, 8, 46, 357, 1685, 442]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v978 : PLift (checkEntries (2^24450) r978 = true) :=
  ⟨by decide +kernel⟩

def r979 : List ℕ := [548, 438, 226, 997, 1257, 300, 80, 341, 1157, 403, 2191, 692, 1279, 114, 963, 1960, 146, 2137, 2909, 1132, 544, 700, 1648, 2507, 1126]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v979 : PLift (checkEntries (2^24475) r979 = true) :=
  ⟨by decide +kernel⟩

def r980 : List ℕ := [1029, 788, 2713, 559, 116, 2057, 3271, 18, 2045, 655, 1224, 302, 1244, 774, 444, 2406, 640, 761, 332, 115, 1175, 391, 611, 1097, 2097]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v980 : PLift (checkEntries (2^24500) r980 = true) :=
  ⟨by decide +kernel⟩

def r981 : List ℕ := [1720, 139, 3, 428, 1796, 1633, 115, 246, 762, 227, 540, 1149, 434, 1787, 638, 2, 3347, 867, 5145, 166, 426, 583, 376, 876, 1046]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v981 : PLift (checkEntries (2^24525) r981 = true) :=
  ⟨by decide +kernel⟩

def r982 : List ℕ := [269, 1064, 1474, 387, 786, 1709, 349, 377, 608, 4728, 270, 2972, 1168, 310, 3215, 282, 981, 3063, 1366, 1243, 808, 523, 770, 637, 209]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v982 : PLift (checkEntries (2^24550) r982 = true) :=
  ⟨by decide +kernel⟩

def r983 : List ℕ := [68, 1459, 525, 1623, 2431, 1655, 817, 705, 250, 65, 838, 536, 974, 452, 646, 719, 71, 2021, 1109, 478, 179, 1148, 6094, 1874, 303]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v983 : PLift (checkEntries (2^24575) r983 = true) :=
  ⟨by decide +kernel⟩

def r984 : List ℕ := [4126, 2363, 2657, 751, 856, 260, 296, 698, 577, 318, 148, 1333, 508, 352, 1419, 7, 4555, 1955, 1286, 62, 1421, 184, 964, 2015, 729]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v984 : PLift (checkEntries (2^24600) r984 = true) :=
  ⟨by decide +kernel⟩

def r985 : List ℕ := [180, 227, 488, 1988, 438, 961, 135, 238, 2090, 94, 162, 2113, 137, 291, 2092, 1930, 721, 2061, 308, 293, 1278, 3146, 1776, 509, 1404]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v985 : PLift (checkEntries (2^24625) r985 = true) :=
  ⟨by decide +kernel⟩

def r986 : List ℕ := [1858, 3099, 3257, 60, 198, 530, 493, 188, 1417, 217, 1213, 1497, 495, 515, 71, 607, 3080, 155, 161, 1558, 196, 1684, 966, 1274, 162]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v986 : PLift (checkEntries (2^24650) r986 = true) :=
  ⟨by decide +kernel⟩

def r987 : List ℕ := [287, 65, 1118, 1885, 361, 1069, 1213, 842, 373, 1430, 4225, 1450, 325, 21, 2788, 771, 1927, 765, 1293, 1343, 913, 483, 1695, 5122, 305]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v987 : PLift (checkEntries (2^24675) r987 = true) :=
  ⟨by decide +kernel⟩

def r988 : List ℕ := [829, 1880, 4577, 370, 1488, 2332, 986, 877, 581, 624, 206, 3991, 128, 1173, 1977, 93, 675, 3327, 1228, 9, 1466, 3298, 1806, 44, 1372]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v988 : PLift (checkEntries (2^24700) r988 = true) :=
  ⟨by decide +kernel⟩

def r989 : List ℕ := [454, 1480, 1054, 507, 672, 405, 435, 504, 1056, 800, 2787, 3100, 1260, 10, 748, 358, 64, 619, 946, 284, 529, 259, 147, 2878, 60]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v989 : PLift (checkEntries (2^24725) r989 = true) :=
  ⟨by decide +kernel⟩

def r990 : List ℕ := [41, 72, 665, 2836, 1180, 823, 5090, 482, 239, 216, 1082, 609, 2067, 2641, 1424, 3713, 104, 2178, 632, 737, 1133, 610, 571, 888, 1998]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v990 : PLift (checkEntries (2^24750) r990 = true) :=
  ⟨by decide +kernel⟩

def r991 : List ℕ := [1223, 2574, 834, 1794, 1465, 645, 3455, 1087, 835, 88, 1467, 722, 492, 698, 2255, 177, 611, 484, 2605, 2843, 681, 985, 3114, 928, 1883]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v991 : PLift (checkEntries (2^24775) r991 = true) :=
  ⟨by decide +kernel⟩

def r992 : List ℕ := [241, 748, 722, 20, 1598, 654, 407, 750, 175, 886, 1209, 943, 217, 1687, 666, 451, 1409, 196, 148, 441, 1027, 230, 786, 260, 303]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v992 : PLift (checkEntries (2^24800) r992 = true) :=
  ⟨by decide +kernel⟩

def r993 : List ℕ := [2253, 2244, 81, 366, 2680, 562, 829, 1212, 17, 2257, 9, 951, 74, 120, 1574, 1636, 591, 2957, 315, 1395, 2887, 2026, 1146, 2760, 1110]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v993 : PLift (checkEntries (2^24825) r993 = true) :=
  ⟨by decide +kernel⟩

def r994 : List ℕ := [695, 968, 2956, 386, 913, 351, 160, 187, 424, 464, 499, 968, 373, 188, 1338, 346, 955, 2449, 398, 1070, 430, 2354, 1257, 872, 3257]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v994 : PLift (checkEntries (2^24850) r994 = true) :=
  ⟨by decide +kernel⟩

def r995 : List ℕ := [627, 1368, 60, 244, 247, 541, 433, 386, 407, 2648, 1331, 3349, 2065, 382, 1438, 3002, 137, 499, 336, 141, 145, 647, 828, 6, 560]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v995 : PLift (checkEntries (2^24875) r995 = true) :=
  ⟨by decide +kernel⟩

def r996 : List ℕ := [508, 263, 700, 1322, 900, 726, 59, 1209, 369, 1404, 1448, 1493, 2433, 326, 1420, 74, 2746, 1495, 1499, 328, 6608, 679, 945, 333, 790]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v996 : PLift (checkEntries (2^24900) r996 = true) :=
  ⟨by decide +kernel⟩

def r997 : List ℕ := [339, 2714, 707, 1018, 193, 3639, 581, 730, 458, 1562, 2887, 4878, 412, 447, 589, 342, 321, 1869, 410, 1178, 1488, 186, 322, 1056, 31]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v997 : PLift (checkEntries (2^24925) r997 = true) :=
  ⟨by decide +kernel⟩

def r998 : List ℕ := [1952, 1221, 341, 541, 131, 1449, 221, 506, 343, 2147, 1586, 1011, 1639, 910, 164, 845, 2714, 342, 496, 1465, 2494, 1669, 250, 274, 1861]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v998 : PLift (checkEntries (2^24950) r998 = true) :=
  ⟨by decide +kernel⟩

def r999 : List ℕ := [903, 502, 835, 358, 173, 1201, 1932, 857, 82, 2422, 1441, 2771, 546, 1957, 910, 2424, 1351, 5099, 470, 17, 61, 28, 2599, 4, 2759]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v999 : PLift (checkEntries (2^24975) r999 = true) :=
  ⟨by decide +kernel⟩

def r1000 : List ℕ := [422, 1099, 133, 382, 6, 1354, 1962, 680, 638, 312, 1990, 1480, 1758, 2905, 553, 216, 1149, 656, 584, 692, 489, 1572, 122, 38, 4]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1000 : PLift (checkEntries (2^25000) r1000 = true) :=
  ⟨by decide +kernel⟩

def r1001 : List ℕ := [679, 3063, 5319, 1790, 206, 427, 740, 25, 32, 61, 208, 17, 662, 266, 530, 2, 391, 154, 175, 3856, 77, 917, 1162, 96, 890]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1001 : PLift (checkEntries (2^25025) r1001 = true) :=
  ⟨by decide +kernel⟩

def r1002 : List ℕ := [4348, 297, 221, 315, 5970, 613, 637, 54, 1991, 1083, 1314, 337, 3462, 266, 572, 1058, 1511, 309, 1019, 49, 5507, 242, 137, 102, 585]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1002 : PLift (checkEntries (2^25050) r1002 = true) :=
  ⟨by decide +kernel⟩

def r1003 : List ℕ := [1378, 475, 76, 405, 80, 1753, 395, 2549, 623, 172, 725, 2134, 654, 324, 884, 1107, 5373, 1533, 1403, 38, 1468, 279, 266, 573, 298]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1003 : PLift (checkEntries (2^25075) r1003 = true) :=
  ⟨by decide +kernel⟩

def r1004 : List ℕ := [9, 241, 690, 2510, 570, 375, 924, 2409, 684, 3219, 1625, 269, 3741, 1104, 70, 787, 1167, 3926, 320, 1115, 345, 2095, 456, 1552, 927]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1004 : PLift (checkEntries (2^25100) r1004 = true) :=
  ⟨by decide +kernel⟩

def r1005 : List ℕ := [699, 329, 167, 1697, 2186, 955, 3414, 681, 1436, 368, 307, 0, 3008, 682, 703, 225, 1164, 1333, 559, 652, 70, 399, 1244, 14, 66]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1005 : PLift (checkEntries (2^25125) r1005 = true) :=
  ⟨by decide +kernel⟩

def r1006 : List ℕ := [28, 1372, 1201, 359, 203, 1361, 232, 727, 1116, 64, 471, 122, 4194, 95, 1569, 1753, 45, 438, 678, 615, 2322, 114, 129, 2380, 2559]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1006 : PLift (checkEntries (2^25150) r1006 = true) :=
  ⟨by decide +kernel⟩

def r1007 : List ℕ := [1975, 16, 989, 1725, 1461, 183, 441, 3003, 2210, 835, 424, 32, 41, 5813, 391, 7413, 219, 12, 1283, 97, 1555, 173, 159, 798, 105]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1007 : PLift (checkEntries (2^25175) r1007 = true) :=
  ⟨by decide +kernel⟩

def r1008 : List ℕ := [2061, 1727, 2287, 90, 774, 298, 452, 121, 700, 1524, 2417, 119, 4299, 69, 702, 1525, 836, 5741, 1824, 275, 2437, 235, 54, 38, 1183]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1008 : PLift (checkEntries (2^25200) r1008 = true) :=
  ⟨by decide +kernel⟩

def r1009 : List ℕ := [323, 1507, 237, 1400, 3491, 618, 225, 454, 2075, 72, 701, 123, 1291, 6155, 2631, 436, 261, 241, 882, 771, 299, 699, 418, 801, 3723]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1009 : PLift (checkEntries (2^25225) r1009 = true) :=
  ⟨by decide +kernel⟩

def r1010 : List ℕ := [452, 31, 609, 737, 2845, 423, 1880, 365, 1493, 654, 869, 439, 591, 1382, 1740, 1401, 147, 1857, 213, 1324, 402, 125, 434, 1910, 215]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1010 : PLift (checkEntries (2^25250) r1010 = true) :=
  ⟨by decide +kernel⟩

def r1011 : List ℕ := [328, 1443, 903, 2123, 432, 900, 330, 939, 119, 3610, 1693, 43, 243, 267, 1308, 26, 843, 1538, 2002, 310, 729, 295, 1338, 590, 511]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1011 : PLift (checkEntries (2^25275) r1011 = true) :=
  ⟨by decide +kernel⟩

def r1012 : List ℕ := [384, 405, 540, 174, 214, 716, 134, 90, 880, 943, 47, 1801, 1440, 5716, 478, 509, 49, 1550, 6, 3052, 1912, 231, 50, 311, 175]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1012 : PLift (checkEntries (2^25300) r1012 = true) :=
  ⟨by decide +kernel⟩

def r1013 : List ℕ := [2413, 643, 1733, 2449, 559, 176, 59, 150, 951, 974, 1000, 2050, 341, 5, 3514, 390, 98, 1924, 520, 494, 2607, 600, 582, 288, 705]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1013 : PLift (checkEntries (2^25325) r1013 = true) :=
  ⟨by decide +kernel⟩

def r1014 : List ℕ := [179, 1479, 1371, 14, 201, 2414, 1803, 3017, 75, 780, 225, 1502, 326, 1035, 1604, 91, 213, 127, 328, 150, 2197, 1858, 1924, 468, 172]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1014 : PLift (checkEntries (2^25350) r1014 = true) :=
  ⟨by decide +kernel⟩

def r1015 : List ℕ := [834, 2005, 3679, 627, 470, 1174, 2616, 1456, 1787, 1694, 848, 47, 138, 119, 402, 268, 56, 96, 814, 409, 2467, 1767, 621, 1306, 829]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1015 : PLift (checkEntries (2^25375) r1015 = true) :=
  ⟨by decide +kernel⟩

def r1016 : List ℕ := [43, 1274, 620, 484, 3744, 1427, 1637, 442, 1225, 1262, 219, 2632, 198, 454, 5759, 58, 27, 895, 1523, 821, 113, 151, 29, 4612, 306]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1016 : PLift (checkEntries (2^25400) r1016 = true) :=
  ⟨by decide +kernel⟩

def r1017 : List ℕ := [1124, 57, 811, 1021, 1300, 1213, 1148, 639, 670, 1979, 1302, 121, 585, 1248, 2815, 236, 1607, 513, 321, 750, 376, 172, 5108, 857, 882]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1017 : PLift (checkEntries (2^25425) r1017 = true) :=
  ⟨by decide +kernel⟩

def r1018 : List ℕ := [18, 976, 1007, 272, 299, 2235, 449, 170, 2483, 36, 537, 694, 1351, 2599, 2389, 403, 3010, 1048, 7020, 37, 562, 83, 866, 444, 825]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1018 : PLift (checkEntries (2^25450) r1018 = true) :=
  ⟨by decide +kernel⟩

def r1019 : List ℕ := [39, 1545, 1354, 197, 1223, 1648, 315, 218, 1867, 529, 500, 1015, 1063, 123, 323, 2239, 2786, 1123, 3092, 3484, 1539, 240, 756, 234, 1235]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1019 : PLift (checkEntries (2^25475) r1019 = true) :=
  ⟨by decide +kernel⟩

def r1020 : List ℕ := [2557, 1407, 12, 949, 295, 76, 751, 680, 233, 836, 33, 584, 1286, 2249, 1404, 350, 315, 66, 262, 1797, 25, 2121, 602, 2138, 1109]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1020 : PLift (checkEntries (2^25500) r1020 = true) :=
  ⟨by decide +kernel⟩

def r1021 : List ℕ := [259, 2061, 708, 277, 1412, 531, 409, 6273, 489, 519, 1271, 51, 205, 0, 126, 2, 643, 1047, 670, 3351, 725, 453, 140, 682, 705]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1021 : PLift (checkEntries (2^25525) r1021 = true) :=
  ⟨by decide +kernel⟩

def r1022 : List ℕ := [3648, 727, 1394, 1925, 1022, 571, 817, 377, 751, 857, 427, 942, 1884, 609, 912, 1021, 381, 130, 3221, 219, 41, 2318, 816, 1894, 657]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1022 : PLift (checkEntries (2^25550) r1022 = true) :=
  ⟨by decide +kernel⟩

def r1023 : List ℕ := [94, 1794, 2162, 2112, 1501, 457, 1430, 1275, 1536, 1568, 186, 1753, 1549, 2313, 139, 3049, 57, 1742, 488, 103, 55, 571, 2014, 2333, 1371]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1023 : PLift (checkEntries (2^25575) r1023 = true) :=
  ⟨by decide +kernel⟩

def r1024 : List ℕ := [569, 72, 1746, 5001, 881, 1497, 1460, 74, 2509, 23, 268, 674, 1419, 598, 477, 1541, 1153, 368, 1571, 582, 136, 1398, 438, 1112, 2341]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1024 : PLift (checkEntries (2^25600) r1024 = true) :=
  ⟨by decide +kernel⟩

def r1025 : List ℕ := [105, 2428, 23, 173, 347, 0, 266, 517, 170, 859, 1872, 76, 255, 1344, 12, 1317, 1126, 714, 341, 1147, 281, 643, 547, 368, 3607]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1025 : PLift (checkEntries (2^25625) r1025 = true) :=
  ⟨by decide +kernel⟩

def r1026 : List ℕ := [39, 3061, 27, 330, 552, 1409, 1863, 2356, 1801, 2256, 607, 311, 1979, 215, 149, 51, 3036, 312, 354, 615, 6215, 795, 122, 1082, 1383]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1026 : PLift (checkEntries (2^25650) r1026 = true) :=
  ⟨by decide +kernel⟩

def r1027 : List ℕ := [373, 482, 1459, 1079, 643, 610, 1382, 44, 981, 66, 70, 634, 1043, 4798, 351, 1212, 3696, 5188, 1757, 984, 511, 461, 411, 2981, 3303]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1027 : PLift (checkEntries (2^25675) r1027 = true) :=
  ⟨by decide +kernel⟩

def r1028 : List ℕ := [726, 679, 452, 393, 103, 1373, 2627, 983, 1195, 19, 226, 778, 2322, 259, 2959, 488, 945, 438, 1621, 20, 373, 327, 449, 213, 967]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1028 : PLift (checkEntries (2^25700) r1028 = true) :=
  ⟨by decide +kernel⟩

def r1029 : List ℕ := [3037, 1274, 1149, 1120, 95, 66, 77, 868, 578, 1158, 745, 5337, 1950, 1368, 287, 1029, 747, 2811, 139, 1277, 618, 1150, 2967, 319, 383]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1029 : PLift (checkEntries (2^25725) r1029 = true) :=
  ⟨by decide +kernel⟩

def r1030 : List ℕ := [987, 361, 379, 1221, 4017, 1300, 2333, 188, 986, 1223, 1766, 489, 1731, 726, 2315, 1625, 1606, 994, 160, 1492, 24, 192, 707, 1930, 2382]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1030 : PLift (checkEntries (2^25750) r1030 = true) :=
  ⟨by decide +kernel⟩

def r1031 : List ℕ := [818, 2067, 586, 6184, 319, 225, 819, 468, 2678, 181, 2022, 2668, 1324, 620, 707, 1751, 1488, 568, 471, 425, 2523, 1003, 556, 1757, 473]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1031 : PLift (checkEntries (2^25775) r1031 = true) :=
  ⟨by decide +kernel⟩

def r1032 : List ℕ := [916, 4326, 3603, 396, 27, 13, 292, 1439, 209, 1044, 2082, 702, 1282, 607, 528, 625, 171, 420, 647, 26, 579, 853, 2814, 893, 1387]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1032 : PLift (checkEntries (2^25800) r1032 = true) :=
  ⟨by decide +kernel⟩

def r1033 : List ℕ := [294, 115, 225, 942, 1100, 1965, 104, 380, 451, 515, 710, 420, 919, 1604, 2957, 1353, 125, 42, 4322, 146, 3920, 231, 505, 572, 537]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1033 : PLift (checkEntries (2^25825) r1033 = true) :=
  ⟨by decide +kernel⟩

def r1034 : List ℕ := [594, 1804, 38, 1912, 1555, 1993, 211, 1597, 1348, 257, 398, 523, 1197, 317, 2072, 259, 280, 295, 2067, 177, 53, 969, 17, 1219, 647]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1034 : PLift (checkEntries (2^25850) r1034 = true) :=
  ⟨by decide +kernel⟩

def r1035 : List ℕ := [113, 470, 1393, 173, 842, 1201, 521, 299, 203, 630, 1532, 1887, 2030, 1598, 1119, 315, 4618, 3055, 989, 1143, 406, 177, 1214, 1154, 1130]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1035 : PLift (checkEntries (2^25875) r1035 = true) :=
  ⟨by decide +kernel⟩

def r1036 : List ℕ := [344, 496, 276, 1919, 36, 269, 627, 68, 294, 448, 86, 845, 6787, 126, 720, 366, 2167, 460, 1488, 787, 2927, 258, 698, 1937, 1032]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1036 : PLift (checkEntries (2^25900) r1036 = true) :=
  ⟨by decide +kernel⟩

def r1037 : List ℕ := [3861, 27, 320, 644, 471, 2705, 919, 373, 3336, 2635, 303, 289, 102, 6153, 3337, 461, 771, 976, 92, 1218, 1845, 2534, 724, 701, 1140]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1037 : PLift (checkEntries (2^25925) r1037 = true) :=
  ⟨by decide +kernel⟩

def r1038 : List ℕ := [331, 3190, 1400, 884, 529, 31, 3425, 421, 824, 4093, 1304, 328, 378, 3579, 210, 690, 564, 68, 1670, 265, 129, 2204, 1157, 185, 426]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1038 : PLift (checkEntries (2^25950) r1038 = true) :=
  ⟨by decide +kernel⟩

def r1039 : List ℕ := [4005, 1735, 100, 612, 187, 1544, 169, 233, 1539, 1556, 188, 46, 171, 1310, 943, 344, 190, 141, 800, 1609, 447, 835, 44, 1344, 784]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1039 : PLift (checkEntries (2^25975) r1039 = true) :=
  ⟨by decide +kernel⟩

def r1040 : List ℕ := [210, 895, 4575, 357, 995, 2412, 212, 778, 948, 2454, 1291, 44, 1066, 830, 566, 92, 1831, 139, 944, 307, 421, 1424, 2112, 28, 3205]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1040 : PLift (checkEntries (2^26000) r1040 = true) :=
  ⟨by decide +kernel⟩

def r1041 : List ℕ := [871, 195, 23, 1916, 699, 84, 473, 612, 1601, 915, 927, 586, 570, 128, 450, 2, 410, 1960, 319, 1134, 291, 2900, 1802, 698, 2857]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1041 : PLift (checkEntries (2^26025) r1041 = true) :=
  ⟨by decide +kernel⟩

def r1042 : List ℕ := [1200, 1861, 1373, 135, 1963, 1927, 2335, 1107, 177, 190, 1873, 291, 112, 2440, 117, 54, 581, 99, 1568, 1063, 1137, 2952, 2497, 921, 208]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1042 : PLift (checkEntries (2^26050) r1042 = true) :=
  ⟨by decide +kernel⟩

def r1043 : List ℕ := [730, 1062, 529, 182, 1107, 210, 2755, 791, 2908, 2639, 964, 366, 2728, 2273, 2137, 815, 105, 1616, 518, 72, 1376, 1825, 42, 118, 519]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1043 : PLift (checkEntries (2^26075) r1043 = true) :=
  ⟨by decide +kernel⟩

def r1044 : List ℕ := [50, 85, 1527, 38, 514, 1722, 2317, 74, 2763, 491, 516, 1105, 73, 130, 2298, 1888, 5654, 2194, 616, 481, 7, 5346, 15, 1288, 1180]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1044 : PLift (checkEntries (2^26100) r1044 = true) :=
  ⟨by decide +kernel⟩

def r1045 : List ℕ := [254, 9, 509, 108, 1526, 1531, 1760, 3114, 272, 497, 55, 1759, 3782, 407, 389, 37, 244, 831, 2040, 1849, 1098, 1300, 584, 1129, 2975]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1045 : PLift (checkEntries (2^26125) r1045 = true) :=
  ⟨by decide +kernel⟩

def r1046 : List ℕ := [1656, 934, 61, 2451, 2150, 925, 382, 39, 2611, 315, 999, 1941, 1542, 417, 79, 1784, 1686, 1691, 2001, 3082, 365, 1368, 430, 547, 1489]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1046 : PLift (checkEntries (2^26150) r1046 = true) :=
  ⟨by decide +kernel⟩

def r1047 : List ℕ := [958, 4825, 497, 77, 1397, 1195, 1297, 1166, 324, 667, 199, 693, 1325, 1724, 1525, 37, 287, 463, 943, 46, 2616, 1230, 1141, 2379, 548]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1047 : PLift (checkEntries (2^26175) r1047 = true) :=
  ⟨by decide +kernel⟩

def r1048 : List ℕ := [472, 1136, 832, 1954, 1651, 683, 1597, 642, 1868, 1748, 1202, 84, 621, 55, 3529, 1914, 2211, 351, 631, 3355, 1944, 511, 247, 1697, 1886]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1048 : PLift (checkEntries (2^26200) r1048 = true) :=
  ⟨by decide +kernel⟩

def r1049 : List ℕ := [852, 5099, 286, 130, 1699, 105, 1601, 1339, 921, 1976, 1741, 391, 1039, 1172, 501, 321, 212, 393, 221, 130, 729, 172, 1140, 1968, 1904]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1049 : PLift (checkEntries (2^26225) r1049 = true) :=
  ⟨by decide +kernel⟩

def r1050 : List ℕ := [7486, 1126, 986, 2606, 841, 435, 3590, 98, 2549, 826, 389, 409, 556, 1262, 396, 827, 29, 252, 846, 163, 184, 1007, 2586, 2975, 1139]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1050 : PLift (checkEntries (2^26250) r1050 = true) :=
  ⟨by decide +kernel⟩

def r1051 : List ℕ := [855, 887, 1422, 603, 288, 63, 3007, 419, 2799, 264, 217, 459, 2696, 203, 1831, 1339, 83, 6080, 3, 241, 2557, 1544, 402, 552, 714]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1051 : PLift (checkEntries (2^26275) r1051 = true) :=
  ⟨by decide +kernel⟩

def r1052 : List ℕ := [622, 155, 631, 492, 4979, 1248, 1034, 140, 151, 2377, 546, 134, 2434, 709, 153, 466, 511, 73, 575, 4546, 1832, 553, 1410, 1203, 2097]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1052 : PLift (checkEntries (2^26300) r1052 = true) :=
  ⟨by decide +kernel⟩

def r1053 : List ℕ := [2130, 1400, 4055, 1412, 1905, 751, 2862, 290, 877, 419, 3586, 41, 927, 2872, 2771, 859, 14, 122, 430, 1126, 2785, 436, 7, 4333, 692]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1053 : PLift (checkEntries (2^26325) r1053 = true) :=
  ⟨by decide +kernel⟩

def r1054 : List ℕ := [1353, 1913, 39, 408, 12, 613, 773, 36, 648, 64, 88, 3316, 2704, 1853, 364, 881, 2802, 1584, 162, 1497, 1220, 808, 40, 1504, 757]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1054 : PLift (checkEntries (2^26350) r1054 = true) :=
  ⟨by decide +kernel⟩

def r1055 : List ℕ := [765, 2471, 586, 5836, 399, 384, 329, 1457, 1551, 2220, 2046, 5240, 596, 323, 2454, 758, 158, 463, 571, 50, 2455, 393, 198, 553, 1342]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1055 : PLift (checkEntries (2^26375) r1055 = true) :=
  ⟨by decide +kernel⟩

def r1056 : List ℕ := [4272, 420, 205, 470, 2629, 1503, 192, 226, 830, 1257, 1183, 2187, 3223, 1055, 1704, 138, 1848, 2947, 449, 1057, 341, 1228, 556, 772, 491]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1056 : PLift (checkEntries (2^26400) r1056 = true) :=
  ⟨by decide +kernel⟩

def r1057 : List ℕ := [269, 1567, 5135, 1294, 216, 2027, 344, 168, 476, 818, 685, 2104, 1064, 280, 2729, 1949, 1103, 911, 397, 282, 142, 446, 649, 2210, 2177]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1057 : PLift (checkEntries (2^26425) r1057 = true) :=
  ⟨by decide +kernel⟩

def r1058 : List ℕ := [566, 560, 110, 476, 1332, 3462, 538, 65, 555, 1240, 300, 84, 286, 67, 830, 413, 1015, 906, 366, 384, 112, 650, 702, 468, 691]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1058 : PLift (checkEntries (2^26450) r1058 = true) :=
  ⟨by decide +kernel⟩

def r1059 : List ℕ := [786, 526, 490, 1281, 774, 270, 1767, 320, 1363, 984, 496, 967, 1307, 233, 261, 364, 5189, 1477, 5062, 349, 503, 302, 151, 1830, 1288]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1059 : PLift (checkEntries (2^26475) r1059 = true) :=
  ⟨by decide +kernel⟩

def r1060 : List ℕ := [186, 1786, 468, 612, 655, 1537, 900, 1023, 3174, 4046, 1949, 89, 51, 469, 535, 80, 149, 2916, 77, 1682, 2272, 2717, 7, 2296, 5020]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1060 : PLift (checkEntries (2^26500) r1060 = true) :=
  ⟨by decide +kernel⟩

def r1061 : List ℕ := [2175, 2256, 512, 156, 3014, 1788, 119, 1997, 1603, 379, 99, 144, 219, 1056, 2071, 2, 1093, 440, 827, 1796, 2331, 1827, 1041, 1976, 1406]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1061 : PLift (checkEntries (2^26525) r1061 = true) :=
  ⟨by decide +kernel⟩

def r1062 : List ℕ := [63, 350, 316, 1757, 1777, 367, 1513, 1652, 16, 1320, 946, 1526, 1515, 1388, 1119, 1139, 482, 2340, 777, 2297, 106, 3705, 3058, 143, 1043]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1062 : PLift (checkEntries (2^26550) r1062 = true) :=
  ⟨by decide +kernel⟩

def r1063 : List ℕ := [888, 1097, 786, 1640, 479, 1388, 28, 2767, 252, 3543, 2218, 2773, 428, 1814, 1643, 1210, 265, 2791, 430, 334, 848, 78, 127, 2242, 447]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1063 : PLift (checkEntries (2^26575) r1063 = true) :=
  ⟨by decide +kernel⟩

def r1064 : List ℕ := [3968, 7, 422, 1703, 1827, 965, 2482, 164, 592, 413, 1886, 1123, 1126, 50, 70, 424, 4579, 1413, 712, 929, 1761, 814, 1677, 215, 3318]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1064 : PLift (checkEntries (2^26600) r1064 = true) :=
  ⟨by decide +kernel⟩

def r1065 : List ℕ := [717, 845, 2185, 1064, 132, 886, 502, 1540, 2187, 1374, 996, 641, 2244, 794, 219, 786, 270, 783, 928, 437, 829, 1267, 1896, 750, 248]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1065 : PLift (checkEntries (2^26625) r1065 = true) :=
  ⟨by decide +kernel⟩

def r1066 : List ℕ := [1466, 630, 1182, 63, 461, 148, 275, 1013, 2092, 45, 281, 1435, 136, 772, 1140, 70, 187, 2833, 5806, 272, 3008, 2206, 940, 933, 23]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1066 : PLift (checkEntries (2^26650) r1066 = true) :=
  ⟨by decide +kernel⟩

def r1067 : List ℕ := [486, 3177, 226, 148, 342, 1415, 3450, 62, 2446, 340, 241, 1730, 200, 4037, 1139, 222, 973, 587, 201, 209, 1154, 224, 307, 3145, 365]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1067 : PLift (checkEntries (2^26675) r1067 = true) :=
  ⟨by decide +kernel⟩

def r1068 : List ℕ := [2628, 3527, 3210, 4466, 207, 85, 1782, 3656, 452, 1568, 205, 2499, 4135, 1470, 740, 1080, 526, 77, 1753, 131, 1399, 1660, 653, 757, 368]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1068 : PLift (checkEntries (2^26700) r1068 = true) :=
  ⟨by decide +kernel⟩

def r1069 : List ℕ := [1103, 836, 545, 790, 236, 1381, 455, 1198, 522, 746, 5324, 81, 835, 105, 645, 386, 17, 1516, 3413, 288, 1866, 439, 6250, 683, 2614]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1069 : PLift (checkEntries (2^26725) r1069 = true) :=
  ⟨by decide +kernel⟩

def r1070 : List ℕ := [363, 6749, 2993, 7, 447, 242, 271, 3702, 1409, 658, 1633, 652, 786, 842, 2249, 612, 431, 1575, 4510, 1016, 2592, 1431, 1362, 31, 135]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1070 : PLift (checkEntries (2^26750) r1070 = true) :=
  ⟨by decide +kernel⟩

def r1071 : List ℕ := [1270, 428, 993, 1518, 703, 5181, 1464, 142, 3022, 43, 2027, 244, 1103, 1876, 127, 441, 3501, 1384, 29, 399, 1135, 283, 21, 1140, 225]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1071 : PLift (checkEntries (2^26775) r1071 = true) :=
  ⟨by decide +kernel⟩

def r1072 : List ℕ := [1928, 2928, 1196, 280, 3188, 536, 1933, 3359, 1172, 982, 1392, 2105, 530, 3721, 1226, 2052, 180, 421, 353, 1052, 2901, 376, 839, 1852, 629]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1072 : PLift (checkEntries (2^26800) r1072 = true) :=
  ⟨by decide +kernel⟩

def r1073 : List ℕ := [2960, 954, 796, 1603, 1534, 1204, 4184, 1254, 214, 63, 146, 2160, 434, 1678, 2228, 418, 1514, 50, 3566, 1518, 1480, 341, 235, 933, 2696]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1073 : PLift (checkEntries (2^26825) r1073 = true) :=
  ⟨by decide +kernel⟩

def r1074 : List ℕ := [253, 689, 150, 237, 31, 46, 389, 210, 1535, 1989, 32, 1783, 175, 507, 1321, 823, 724, 3773, 351, 829, 84, 1635, 919, 1389, 3323]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1074 : PLift (checkEntries (2^26850) r1074 = true) :=
  ⟨by decide +kernel⟩

def r1075 : List ℕ := [1786, 398, 20, 331, 690, 898, 79, 3763, 73, 714, 721, 210, 1358, 2778, 84, 390, 3813, 837, 1360, 294, 1167, 392, 180, 389, 914]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1075 : PLift (checkEntries (2^26875) r1075 = true) :=
  ⟨by decide +kernel⟩

def r1076 : List ℕ := [2905, 6363, 2500, 346, 2386, 1300, 1498, 117, 359, 1492, 4, 580, 230, 2726, 1357, 224, 391, 176, 2511, 512, 569, 458, 236, 668, 1497]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1076 : PLift (checkEntries (2^26900) r1076 = true) :=
  ⟨by decide +kernel⟩

def r1077 : List ℕ := [4021, 85, 201, 2725, 3985, 4996, 1579, 4269, 684, 524, 663, 350, 2020, 115, 163, 39, 789, 1151, 972, 301, 1917, 2035, 1149, 1161, 2089]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1077 : PLift (checkEntries (2^26925) r1077 = true) :=
  ⟨by decide +kernel⟩

def r1078 : List ℕ := [1444, 174, 629, 166, 2097, 601, 1383, 2199, 3662, 622, 1060, 944, 117, 83, 45, 1561, 288, 1811, 60, 156, 1033, 795, 1609, 2483, 287]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1078 : PLift (checkEntries (2^26950) r1078 = true) :=
  ⟨by decide +kernel⟩

def r1079 : List ℕ := [3607, 2520, 1370, 415, 82, 147, 844, 4845, 2856, 1684, 9, 1178, 58, 3566, 1351, 892, 639, 2944, 4503, 84, 1476, 392, 1260, 265, 449]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1079 : PLift (checkEntries (2^26975) r1079 = true) :=
  ⟨by decide +kernel⟩

def r1080 : List ℕ := [655, 151, 293, 264, 1374, 527, 866, 433, 175, 631, 155, 400, 1007, 109, 1119, 1741, 438, 593, 68, 666, 1679, 2677, 121, 1337, 334]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1080 : PLift (checkEntries (2^27000) r1080 = true) :=
  ⟨by decide +kernel⟩

def r1081 : List ℕ := [4430, 137, 3, 111, 5228, 374, 994, 1857, 27, 30, 1289, 1159, 913, 3618, 1335, 2, 2370, 1101, 1247, 313, 1537, 547, 236, 3136, 245]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1081 : PLift (checkEntries (2^27025) r1081 = true) :=
  ⟨by decide +kernel⟩

def r1082 : List ℕ := [2316, 1364, 823, 947, 1111, 12, 604, 2108, 346, 895, 513, 1199, 480, 1729, 2158, 4235, 1700, 168, 705, 2269, 304, 1720, 1264, 536, 1012]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1082 : PLift (checkEntries (2^27050) r1082 = true) :=
  ⟨by decide +kernel⟩

def r1083 : List ℕ := [2271, 57, 1425, 868, 447, 2808, 3625, 465, 223, 250, 449, 1213, 2244, 445, 2444, 117, 84, 9, 819, 1369, 1134, 829, 374, 1246, 3282]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1083 : PLift (checkEntries (2^27075) r1083 = true) :=
  ⟨by decide +kernel⟩

def r1084 : List ℕ := [741, 637, 467, 3115, 136, 1005, 73, 2371, 380, 1809, 1553, 564, 7, 3282, 91, 1661, 404, 240, 734, 1236, 474, 2249, 1201, 3325, 681]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1084 : PLift (checkEntries (2^27100) r1084 = true) :=
  ⟨by decide +kernel⟩

def r1085 : List ℕ := [255, 277, 13, 1737, 2759, 186, 263, 1168, 131, 1468, 1585, 426, 264, 883, 87, 283, 81, 393, 166, 161, 296, 1625, 3046, 684, 168]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1085 : PLift (checkEntries (2^27125) r1085 = true) :=
  ⟨by decide +kernel⟩

def r1086 : List ℕ := [1573, 85, 51, 985, 1476, 1179, 516, 82, 1192, 2493, 303, 828, 179, 353, 27, 1090, 24, 1036, 893, 293, 1763, 2718, 648, 593, 1251]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1086 : PLift (checkEntries (2^27150) r1086 = true) :=
  ⟨by decide +kernel⟩

def r1087 : List ℕ := [583, 1273, 402, 2027, 1652, 543, 674, 39, 389, 568, 4385, 1565, 1146, 48, 2660, 215, 2366, 1596, 1165, 1016, 672, 217, 250, 1113, 916]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1087 : PLift (checkEntries (2^27175) r1087 = true) :=
  ⟨by decide +kernel⟩

def r1088 : List ℕ := [1017, 203, 5106, 1888, 995, 153, 566, 394, 458, 3418, 615, 4340, 804, 230, 94, 2248, 420, 2512, 2050, 1242, 348, 365, 108, 503, 2187]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1088 : PLift (checkEntries (2^27200) r1088 = true) :=
  ⟨by decide +kernel⟩

def r1089 : List ℕ := [166, 1075, 2272, 527, 3410, 4432, 3370, 1992, 2028, 1922, 1036, 5280, 3272, 1971, 698, 865, 2249, 1680, 754, 4074, 346, 1995, 198, 1585, 69]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1089 : PLift (checkEntries (2^27225) r1089 = true) :=
  ⟨by decide +kernel⟩

def r1090 : List ℕ := [267, 2093, 1065, 880, 481, 718, 76, 2826, 3041, 1296, 1143, 233, 442, 2590, 1446, 515, 875, 406, 608, 1100, 2019, 1950, 364, 1253, 2434]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1090 : PLift (checkEntries (2^27250) r1090 = true) :=
  ⟨by decide +kernel⟩

def r1091 : List ℕ := [1056, 1269, 2993, 3053, 116, 848, 2406, 954, 3187, 166, 238, 4799, 5209, 173, 653, 543, 516, 861, 2931, 481, 3013, 2583, 1018, 2678, 1604]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1091 : PLift (checkEntries (2^27275) r1091 = true) :=
  ⟨by decide +kernel⟩

def r1092 : List ℕ := [266, 275, 1931, 546, 93, 3053, 252, 3456, 1998, 59, 2447, 216, 635, 169, 648, 528, 2449, 407, 1679, 519, 1004, 1592, 280, 811, 8087]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1092 : PLift (checkEntries (2^27300) r1092 = true) :=
  ⟨by decide +kernel⟩

def r1093 : List ℕ := [1087, 1875, 35, 1532, 2583, 1280, 1013, 925, 220, 2111, 211, 563, 615, 1220, 349, 1390, 571, 1359, 503, 813, 945, 2287, 516, 10, 488]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1093 : PLift (checkEntries (2^27325) r1093 = true) :=
  ⟨by decide +kernel⟩

def r1094 : List ℕ := [880, 2125, 1577, 353, 1419, 1089, 246, 2334, 1815, 354, 512, 2685, 484, 590, 1124, 350, 925, 496, 873, 1577, 439, 146, 764, 418, 563]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1094 : PLift (checkEntries (2^27350) r1094 = true) :=
  ⟨by decide +kernel⟩

def r1095 : List ℕ := [698, 1506, 3752, 1814, 1311, 344, 547, 672, 95, 1275, 979, 481, 445, 743, 1668, 619, 1161, 128, 798, 2176, 26, 3010, 3245, 1740, 1217]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1095 : PLift (checkEntries (2^27375) r1095 = true) :=
  ⟨by decide +kernel⟩

def r1096 : List ℕ := [366, 4144, 106, 2355, 1436, 434, 2429, 356, 666, 133, 380, 38, 12, 546, 667, 135, 464, 185, 14, 86, 544, 1770, 465, 1097, 1454]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1096 : PLift (checkEntries (2^27400) r1096 = true) :=
  ⟨by decide +kernel⟩

def r1097 : List ℕ := [1695, 525, 2240, 467, 2718, 617, 376, 132, 1414, 1164, 2906, 334, 237, 159, 3939, 292, 2782, 841, 1574, 537, 1877, 1387, 1481, 2021, 369]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1097 : PLift (checkEntries (2^27425) r1097 = true) :=
  ⟨by decide +kernel⟩

def r1098 : List ℕ := [148, 230, 645, 1483, 16, 2368, 1578, 556, 925, 240, 1242, 3924, 1130, 260, 277, 495, 615, 1000, 899, 1027, 3432, 620, 1041, 1164, 745]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1098 : PLift (checkEntries (2^27450) r1098 = true) :=
  ⟨by decide +kernel⟩

def r1099 : List ℕ := [2705, 1322, 377, 80, 565, 489, 515, 1324, 1108, 1618, 501, 3286, 1715, 401, 1835, 584, 34, 302, 1052, 176, 1943, 22, 1416, 2599, 3044]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1099 : PLift (checkEntries (2^27475) r1099 = true) :=
  ⟨by decide +kernel⟩

def r1100 : List ℕ := [710, 2567, 1174, 1949, 261, 522, 700, 2201, 3667, 628, 655, 784, 373, 948, 151, 1043, 418, 2433, 25, 46, 1882, 1339, 918, 1197, 897]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1100 : PLift (checkEntries (2^27500) r1100 = true) :=
  ⟨by decide +kernel⟩

def r1101 : List ℕ := [277, 1884, 459, 1218, 554, 746, 54, 13, 212, 675, 973, 1358, 167, 1385, 4695, 2, 2178, 49, 3136, 2128, 102, 4, 164, 1634, 903]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1101 : PLift (checkEntries (2^27525) r1101 = true) :=
  ⟨by decide +kernel⟩

def r1102 : List ℕ := [805, 2848, 661, 27, 591, 1402, 1336, 268, 614, 876, 818, 1403, 252, 1215, 368, 988, 304, 104, 397, 950, 914, 1997, 3514, 40, 249]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1102 : PLift (checkEntries (2^27550) r1102 = true) :=
  ⟨by decide +kernel⟩

def r1103 : List ℕ := [529, 2625, 155, 234, 1196, 1023, 177, 1033, 459, 767, 853, 835, 864, 138, 217, 1996, 0, 108, 9, 1168, 422, 2835, 552, 2601, 304]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1103 : PLift (checkEntries (2^27575) r1103 = true) :=
  ⟨by decide +kernel⟩

def r1104 : List ℕ := [1836, 772, 4964, 1392, 545, 2287, 833, 1752, 870, 101, 2228, 3142, 1604, 543, 2447, 1061, 1128, 128, 1035, 595, 580, 270, 1235, 2829, 334]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1104 : PLift (checkEntries (2^27600) r1104 = true) :=
  ⟨by decide +kernel⟩

def r1105 : List ℕ := [97, 234, 312, 481, 820, 456, 6136, 3050, 897, 3265, 1884, 1053, 588, 315, 3601, 143, 1181, 1491, 3117, 683, 576, 2788, 232, 1397, 1186]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1105 : PLift (checkEntries (2^27625) r1105 = true) :=
  ⟨by decide +kernel⟩

def r1106 : List ℕ := [328, 1841, 1951, 705, 630, 1785, 46, 1593, 2157, 914, 2791, 442, 7414, 2325, 237, 1209, 1506, 444, 1274, 780, 3461, 208, 164, 2524, 388]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1106 : PLift (checkEntries (2^27650) r1106 = true) :=
  ⟨by decide +kernel⟩

def r1107 : List ℕ := [302, 243, 1341, 392, 235, 662, 22, 3036, 896, 37, 237, 888, 24, 551, 1826, 107, 2714, 970, 1556, 1378, 142, 1489, 5366, 254, 69]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1107 : PLift (checkEntries (2^27675) r1107 = true) :=
  ⟨by decide +kernel⟩

def r1108 : List ℕ := [1269, 1640, 1012, 2531, 4387, 185, 4001, 5, 309, 104, 1275, 573, 567, 3792, 99, 344, 517, 1020, 887, 1108, 380, 73, 507, 5090, 538]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1108 : PLift (checkEntries (2^27700) r1108 = true) :=
  ⟨by decide +kernel⟩

def r1109 : List ℕ := [1641, 130, 269, 1246, 1455, 786, 29, 237, 188, 2280, 2023, 4802, 1727, 566, 950, 462, 603, 208, 1056, 448, 741, 805, 1400, 747, 512]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1109 : PLift (checkEntries (2^27725) r1109 = true) :=
  ⟨by decide +kernel⟩

def r1110 : List ℕ := [1699, 422, 2256, 656, 1353, 1589, 3268, 1201, 314, 828, 1346, 4028, 1284, 60, 1007, 233, 211, 181, 603, 714, 1931, 1170, 1524, 380, 106]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1110 : PLift (checkEntries (2^27750) r1110 = true) :=
  ⟨by decide +kernel⟩

def r1111 : List ℕ := [2295, 785, 653, 774, 1014, 108, 921, 10, 1585, 297, 2708, 995, 665, 3405, 114, 594, 348, 2297, 2212, 623, 840, 803, 1249, 946, 416]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1111 : PLift (checkEntries (2^27775) r1111 = true) :=
  ⟨by decide +kernel⟩

def r1112 : List ℕ := [579, 2984, 792, 319, 1570, 309, 449, 3299, 54, 611, 1482, 4760, 147, 3029, 59, 506, 755, 480, 310, 368, 3154, 858, 139, 362, 1161]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1112 : PLift (checkEntries (2^27800) r1112 = true) :=
  ⟨by decide +kernel⟩

def r1113 : List ℕ := [979, 79, 657, 1115, 364, 1537, 1684, 894, 1174, 517, 310, 214, 678, 2099, 205, 2717, 2927, 824, 4863, 527, 26, 35, 1280, 83, 382]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1113 : PLift (checkEntries (2^27825) r1113 = true) :=
  ⟨by decide +kernel⟩

def r1114 : List ℕ := [780, 27, 354, 1302, 2255, 419, 2475, 249, 3197, 1432, 1531, 743, 1253, 470, 1689, 601, 333, 3173, 4493, 1392, 253, 1607, 1873, 693, 644]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1114 : PLift (checkEntries (2^27850) r1114 = true) :=
  ⟨by decide +kernel⟩

def r1115 : List ℕ := [197, 248, 203, 2489, 695, 453, 1703, 42, 825, 2220, 194, 1967, 323, 559, 4903, 1864, 986, 669, 1008, 742, 1913, 828, 17, 792, 665]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1115 : PLift (checkEntries (2^27875) r1115 = true) :=
  ⟨by decide +kernel⟩

def r1116 : List ℕ := [194, 3222, 1175, 2701, 1434, 4587, 809, 831, 267, 147, 2845, 675, 1115, 595, 1409, 57, 561, 133, 734, 464, 1865, 165, 1887, 2142, 4069]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1116 : PLift (checkEntries (2^27900) r1116 = true) :=
  ⟨by decide +kernel⟩

def r1117 : List ℕ := [4682, 1664, 1106, 1770, 2270, 1506, 125, 1733, 316, 621, 384, 142, 657, 48, 160, 180, 208, 1049, 4002, 1024, 3369, 2997, 2342, 4606, 420]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1117 : PLift (checkEntries (2^27925) r1117 = true) :=
  ⟨by decide +kernel⟩

def r1118 : List ℕ := [142, 1560, 4876, 858, 2912, 1810, 377, 832, 664, 1667, 1914, 1272, 726, 578, 512, 159, 4591, 864, 34, 580, 123, 6527, 1659, 6, 301]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1118 : PLift (checkEntries (2^27950) r1118 = true) :=
  ⟨by decide +kernel⟩

def r1119 : List ℕ := [2471, 2827, 3219, 225, 415, 1248, 457, 1178, 900, 336, 58, 1008, 793, 1515, 902, 2801, 3784, 366, 709, 1023, 287, 31, 6172, 981, 1603]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1119 : PLift (checkEntries (2^27975) r1119 = true) :=
  ⟨by decide +kernel⟩

def r1120 : List ℕ := [976, 1650, 1229, 1050, 166, 268, 1037, 4389, 426, 809, 93, 4247, 1967, 785, 308, 1345, 323, 2689, 1072, 899, 344, 874, 3345, 186, 4307]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1120 : PLift (checkEntries (2^28000) r1120 = true) :=
  ⟨by decide +kernel⟩

def r1121 : List ℕ := [1351, 785, 952, 2151, 229, 4973, 292, 200, 954, 2468, 2224, 761, 2704, 356, 1168, 2, 290, 786, 390, 615, 380, 2062, 892, 1109, 57]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1121 : PLift (checkEntries (2^28025) r1121 = true) :=
  ⟨by decide +kernel⟩

def r1122 : List ℕ := [49, 1794, 489, 591, 41, 320, 1046, 907, 612, 1017, 24, 991, 277, 1230, 4139, 518, 35, 1581, 2136, 522, 525, 1020, 862, 436, 1344]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1122 : PLift (checkEntries (2^28050) r1122 = true) :=
  ⟨by decide +kernel⟩

def r1123 : List ℕ := [2580, 688, 190, 548, 277, 1026, 3468, 2725, 5308, 719, 927, 945, 128, 1844, 590, 353, 483, 1153, 130, 400, 1224, 1570, 583, 2535, 997]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1123 : PLift (checkEntries (2^28075) r1123 = true) :=
  ⟨by decide +kernel⟩

def r1124 : List ℕ := [955, 560, 396, 481, 95, 683, 1256, 49, 4229, 422, 97, 233, 3017, 227, 404, 42, 6125, 1375, 184, 995, 411, 389, 329, 2339, 48]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1124 : PLift (checkEntries (2^28100) r1124 = true) :=
  ⟨by decide +kernel⟩

def r1125 : List ℕ := [1600, 288, 3713, 2120, 717, 165, 1074, 910, 101, 264, 354, 768, 1076, 1032, 263, 266, 2106, 1168, 2421, 754, 750, 1066, 716, 1830, 707]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1125 : PLift (checkEntries (2^28125) r1125 = true) :=
  ⟨by decide +kernel⟩

def r1126 : List ℕ := [21, 2062, 2016, 34, 177, 1384, 2024, 2398, 655, 542, 1131, 474, 1642, 530, 184, 1920, 251, 45, 790, 1970, 98, 1130, 1024, 586, 1812]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1126 : PLift (checkEntries (2^28150) r1126 = true) :=
  ⟨by decide +kernel⟩

def r1127 : List ℕ := [4563, 1552, 2172, 1491, 2398, 1321, 2785, 2654, 621, 4458, 3824, 289, 356, 3511, 287, 2156, 1722, 2240, 357, 942, 3022, 201, 5, 1363, 745]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1127 : PLift (checkEntries (2^28175) r1127 = true) :=
  ⟨by decide +kernel⟩

def r1128 : List ℕ := [2238, 2212, 1532, 162, 1024, 4124, 601, 135, 424, 94, 2023, 841, 1157, 1085, 2087, 113, 126, 86, 240, 1124, 26, 1717, 4806, 530, 1592]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1128 : PLift (checkEntries (2^28200) r1128 = true) :=
  ⟨by decide +kernel⟩

def r1129 : List ℕ := [825, 351, 549, 745, 143, 2214, 1537, 353, 311, 2069, 1365, 757, 767, 519, 2528, 184, 1545, 276, 737, 2260, 131, 2436, 199, 595, 1694]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1129 : PLift (checkEntries (2^28225) r1129 = true) :=
  ⟨by decide +kernel⟩

def r1130 : List ℕ := [1421, 1954, 3430, 504, 2186, 2193, 1394, 784, 9, 887, 1200, 364, 1002, 1998, 11, 8165, 347, 485, 913, 2010, 13, 150, 1256, 666, 3152]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1130 : PLift (checkEntries (2^28250) r1130 = true) :=
  ⟨by decide +kernel⟩

def r1131 : List ℕ := [1198, 1571, 1009, 701, 428, 604, 31, 330, 602, 369, 491, 1189, 3626, 1733, 656, 550, 15, 1860, 2582, 684, 2650, 14, 3697, 401, 453]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1131 : PLift (checkEntries (2^28275) r1131 = true) :=
  ⟨by decide +kernel⟩

def r1132 : List ℕ := [699, 2214, 359, 485, 402, 373, 6, 354, 361, 983, 1695, 1414, 1284, 371, 210, 337, 153, 410, 1850, 820, 879, 1534, 553, 1555, 52]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1132 : PLift (checkEntries (2^28300) r1132 = true) :=
  ⟨by decide +kernel⟩

def r1133 : List ℕ := [59, 541, 588, 141, 2713, 869, 840, 396, 919, 351, 4022, 315, 959, 1347, 1586, 153, 32, 1992, 1465, 2678, 724, 109, 208, 3527, 1220]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1133 : PLift (checkEntries (2^28325) r1133 = true) :=
  ⟨by decide +kernel⟩

def r1134 : List ℕ := [468, 137, 1189, 572, 1352, 2037, 1346, 529, 337, 1393, 743, 75, 1535, 1576, 1334, 846, 499, 208, 57, 235, 1021, 1789, 89, 4586, 9]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1134 : PLift (checkEntries (2^28350) r1134 = true) :=
  ⟨by decide +kernel⟩

def r1135 : List ℕ := [317, 1051, 1412, 145, 344, 6110, 100, 355, 621, 422, 121, 1594, 371, 2810, 854, 994, 1332, 1225, 925, 3448, 104, 1380, 1097, 1829, 507]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1135 : PLift (checkEntries (2^28375) r1135 = true) :=
  ⟨by decide +kernel⟩

def r1136 : List ℕ := [703, 1374, 364, 215, 111, 1917, 2406, 960, 366, 694, 341, 4001, 1930, 282, 3288, 683, 13, 616, 1573, 220, 873, 1387, 2673, 2103, 48]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1136 : PLift (checkEntries (2^28400) r1136 = true) :=
  ⟨by decide +kernel⟩

def r1137 : List ℕ := [2473, 1079, 1408, 482, 386, 13, 100, 1289, 1409, 907, 784, 1091, 2242, 645, 163, 234, 143, 130, 1041, 646, 164, 618, 333, 354, 1258]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1137 : PLift (checkEntries (2^28425) r1137 = true) :=
  ⟨by decide +kernel⟩

def r1138 : List ℕ := [216, 757, 1797, 1618, 3808, 2701, 218, 1093, 1114, 233, 501, 855, 959, 712, 669, 460, 963, 580, 1370, 304, 1826, 332, 1979, 1697, 456]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1138 : PLift (checkEntries (2^28450) r1138 = true) :=
  ⟨by decide +kernel⟩

def r1139 : List ℕ := [1644, 49, 301, 1088, 211, 1036, 719, 2472, 5482, 1303, 1871, 254, 6, 27, 145, 1757, 1230, 646, 976, 1406, 3817, 3659, 505, 808, 134]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1139 : PLift (checkEntries (2^28475) r1139 = true) :=
  ⟨by decide +kernel⟩

def r1140 : List ℕ := [996, 105, 210, 1838, 187, 484, 1283, 1355, 501, 1359, 2838, 574, 640, 674, 121, 1995, 315, 340, 547, 3848, 1853, 964, 583, 415, 1054]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1140 : PLift (checkEntries (2^28500) r1140 = true) :=
  ⟨by decide +kernel⟩

def r1141 : List ℕ := [395, 1371, 81, 811, 1118, 3507, 2856, 497, 198, 512, 1211, 646, 3693, 246, 1042, 2, 1114, 285, 3231, 1322, 164, 3043, 639, 1212, 513]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1141 : PLift (checkEntries (2^28525) r1141 = true) :=
  ⟨by decide +kernel⟩

def r1142 : List ℕ := [25, 688, 248, 2526, 1365, 20, 279, 1627, 1354, 393, 1902, 138, 281, 3309, 645, 65, 655, 536, 2475, 2308, 975, 252, 5, 311, 1650]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1142 : PLift (checkEntries (2^28550) r1142 = true) :=
  ⟨by decide +kernel⟩

def r1143 : List ℕ := [1146, 759, 806, 994, 569, 792, 349, 1074, 1926, 996, 2231, 184, 4796, 1023, 508, 59, 144, 295, 2570, 1661, 1148, 1389, 931, 1838, 966]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1143 : PLift (checkEntries (2^28575) r1143 = true) :=
  ⟨by decide +kernel⟩

def r1144 : List ℕ := [1299, 747, 82, 459, 579, 49, 86, 8051, 778, 359, 497, 2042, 423, 1558, 36, 546, 1179, 620, 105, 130, 200, 548, 1623, 720, 1135]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1144 : PLift (checkEntries (2^28600) r1144 = true) :=
  ⟨by decide +kernel⟩

def r1145 : List ℕ := [1299, 302, 1755, 129, 1098, 2183, 1301, 122, 4243, 2585, 2939, 2515, 4236, 557, 1456, 5575, 1593, 2914, 864, 828, 538, 801, 285, 423, 976]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1145 : PLift (checkEntries (2^28625) r1145 = true) :=
  ⟨by decide +kernel⟩

def r1146 : List ℕ := [194, 1238, 4110, 1299, 659, 651, 2961, 107, 19, 382, 198, 644, 2023, 2249, 1400, 2120, 2357, 2085, 303, 1646, 88, 97, 227, 2082, 1366]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1146 : PLift (checkEntries (2^28650) r1146 = true) :=
  ⟨by decide +kernel⟩

def r1147 : List ℕ := [777, 222, 213, 1125, 1239, 4263, 590, 179, 648, 187, 3001, 984, 592, 622, 40, 2606, 2458, 395, 415, 6201, 2929, 333, 21, 756, 204]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1147 : PLift (checkEntries (2^28675) r1147 = true) :=
  ⟨by decide +kernel⟩

def r1148 : List ℕ := [832, 1335, 236, 92, 158, 721, 295, 97, 1031, 360, 2426, 732, 3088, 1555, 41, 1309, 2244, 375, 4071, 2162, 208, 1474, 1468, 2794, 892]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1148 : PLift (checkEntries (2^28700) r1148 = true) :=
  ⟨by decide +kernel⟩

def r1149 : List ℕ := [37, 481, 2188, 43, 1368, 206, 195, 733, 232, 3983, 1345, 6, 4046, 895, 1002, 3661, 381, 144, 1101, 1794, 264, 741, 782, 38, 2274]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1149 : PLift (checkEntries (2^28725) r1149 = true) :=
  ⟨by decide +kernel⟩

def r1150 : List ℕ := [1796, 266, 206, 507, 322, 1094, 3238, 1499, 915, 1468, 281, 602, 483, 1331, 1220, 2083, 1082, 522, 2281, 578, 2630, 417, 679, 361, 53]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1150 : PLift (checkEntries (2^28750) r1150 = true) :=
  ⟨by decide +kernel⟩

def r1151 : List ℕ := [685, 511, 1532, 36, 1176, 445, 5759, 135, 1265, 165, 1502, 1440, 477, 1344, 308, 122, 658, 1212, 3, 656, 376, 620, 1291, 708, 581]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1151 : PLift (checkEntries (2^28775) r1151 = true) :=
  ⟨by decide +kernel⟩

def r1152 : List ℕ := [103, 377, 1859, 353, 1771, 3006, 540, 833, 503, 5, 1256, 599, 549, 676, 129, 7, 487, 2351, 1145, 2209, 790, 2908, 1185, 2844, 561]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1152 : PLift (checkEntries (2^28800) r1152 = true) :=
  ⟨by decide +kernel⟩

def r1153 : List ℕ := [1792, 3632, 1966, 1495, 1245, 1597, 255, 1854, 350, 283, 473, 323, 1301, 177, 394, 284, 240, 24, 1033, 3064, 2211, 413, 1311, 363, 2930]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1153 : PLift (checkEntries (2^28825) r1153 = true) :=
  ⟨by decide +kernel⟩

def r1154 : List ℕ := [564, 956, 243, 1514, 121, 103, 330, 229, 1712, 476, 471, 423, 1886, 1009, 860, 1976, 864, 6, 61, 2594, 270, 187, 970, 36, 163]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1154 : PLift (checkEntries (2^28850) r1154 = true) :=
  ⟨by decide +kernel⟩

def r1155 : List ℕ := [258, 54, 443, 221, 176, 194, 895, 360, 161, 966, 1002, 643, 199, 309, 26, 3831, 1091, 1101, 480, 854, 192, 1112, 77, 1285, 2259]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1155 : PLift (checkEntries (2^28875) r1155 = true) :=
  ⟨by decide +kernel⟩

def r1156 : List ℕ := [344, 2518, 446, 386, 422, 2955, 351, 2398, 448, 59, 424, 2755, 1431, 357, 6, 3084, 80, 99, 84, 113, 799, 820, 548, 408, 180]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1156 : PLift (checkEntries (2^28900) r1156 = true) :=
  ⟨by decide +kernel⟩

def r1157 : List ℕ := [1717, 1367, 1195, 346, 1642, 153, 278, 3193, 1467, 49, 2453, 468, 2662, 1365, 265, 329, 44, 461, 380, 323, 121, 8, 643, 298, 4445]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1157 : PLift (checkEntries (2^28925) r1157 = true) :=
  ⟨by decide +kernel⟩

def r1158 : List ℕ := [448, 144, 740, 481, 370, 673, 1479, 204, 782, 2675, 246, 7, 2278, 1851, 508, 583, 72, 3933, 69, 144, 1607, 2372, 383, 85, 1014]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1158 : PLift (checkEntries (2^28950) r1158 = true) :=
  ⟨by decide +kernel⟩

def r1159 : List ℕ := [146, 3273, 256, 90, 1398, 723, 1097, 2786, 331, 131, 8412, 156, 653, 1084, 1706, 48, 232, 1947, 1939, 1910, 733, 9, 852, 2449, 918]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1159 : PLift (checkEntries (2^28975) r1159 = true) :=
  ⟨by decide +kernel⟩

def r1160 : List ℕ := [1467, 1613, 116, 1963, 923, 719, 811, 296, 2305, 3023, 1597, 445, 318, 859, 2441, 53, 5489, 2293, 582, 1230, 1002, 4, 349, 817, 393]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1160 : PLift (checkEntries (2^29000) r1160 = true) :=
  ⟨by decide +kernel⟩

def r1161 : List ℕ := [258, 800, 63, 7437, 1577, 676, 206, 2288, 1842, 210, 2967, 2371, 1346, 296, 2407, 2, 191, 229, 1262, 1724, 370, 1032, 2059, 1638, 2254]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1161 : PLift (checkEntries (2^29025) r1161 = true) :=
  ⟨by decide +kernel⟩

def r1162 : List ℕ := [619, 1778, 2529, 2369, 1067, 674, 3332, 437, 245, 2006, 2202, 3393, 787, 1469, 2316, 80, 73, 1746, 1885, 3600, 2026, 82, 980, 702, 4171]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1162 : PLift (checkEntries (2^29050) r1162 = true) :=
  ⟨by decide +kernel⟩

def r1163 : List ℕ := [2538, 2531, 395, 12, 844, 673, 524, 1327, 1172, 402, 296, 666, 2108, 2173, 213, 252, 11, 77, 634, 4199, 537, 517, 13, 4403, 41]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1163 : PLift (checkEntries (2^29075) r1163 = true) :=
  ⟨by decide +kernel⟩

def r1164 : List ℕ := [1753, 1257, 1020, 974, 283, 193, 933, 24, 2079, 2778, 2558, 2505, 69, 4408, 284, 3870, 633, 2130, 563, 734, 2041, 851, 525, 2132, 105]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1164 : PLift (checkEntries (2^29100) r1164 = true) :=
  ⟨by decide +kernel⟩

def r1165 : List ℕ := [621, 1716, 1172, 1363, 11, 381, 6598, 145, 744, 304, 810, 383, 1462, 2401, 4464, 66, 1688, 19, 3005, 330, 1918, 151, 1146, 1039, 3837]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1165 : PLift (checkEntries (2^29125) r1165 = true) :=
  ⟨by decide +kernel⟩

def r1166 : List ℕ := [1692, 675, 2622, 430, 1967, 50, 1505, 165, 2650, 1278, 1394, 464, 789, 977, 1046, 570, 1621, 580, 1318, 388, 1147, 1425, 97, 2313, 1731]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1166 : PLift (checkEntries (2^29150) r1166 = true) :=
  ⟨by decide +kernel⟩

def r1167 : List ℕ := [874, 1704, 898, 489, 482, 244, 4397, 1768, 806, 2063, 488, 246, 1420, 819, 1221, 251, 1464, 380, 729, 722, 124, 97, 1191, 382, 199]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1167 : PLift (checkEntries (2^29175) r1167 = true) :=
  ⟨by decide +kernel⟩

def r1168 : List ℕ := [69, 17, 1638, 1113, 1889, 1241, 96, 403, 1824, 1320, 3112, 101, 321, 156, 1497, 2024, 1538, 421, 616, 3393, 2774, 1559, 58, 597, 626]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1168 : PLift (checkEntries (2^29200) r1168 = true) :=
  ⟨by decide +kernel⟩

def r1169 : List ℕ := [141, 1682, 232, 898, 970, 2129, 38, 58, 66, 6, 4436, 1317, 353, 1854, 2785, 650, 1425, 2589, 323, 188, 567, 1271, 864, 533, 1279]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1169 : PLift (checkEntries (2^29225) r1169 = true) :=
  ⟨by decide +kernel⟩

def r1170 : List ℕ := [190, 64, 173, 903, 229, 847, 354, 317, 1057, 36, 231, 434, 1694, 49, 3240, 714, 1408, 435, 245, 1308, 634, 464, 627, 189, 2272]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1170 : PLift (checkEntries (2^29250) r1170 = true) :=
  ⟨by decide +kernel⟩

def r1171 : List ℕ := [1626, 958, 3059, 571, 1279, 912, 2000, 1667, 258, 99, 254, 1256, 1576, 1200, 1141, 3300, 1332, 848, 3062, 1202, 1115, 347, 81, 508, 219]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1171 : PLift (checkEntries (2^29275) r1171 = true) :=
  ⟨by decide +kernel⟩

def r1172 : List ℕ := [906, 383, 2784, 1990, 2242, 368, 2287, 1683, 956, 488, 889, 2977, 350, 249, 1717, 2061, 307, 301, 74, 1022, 228, 1259, 309, 1162, 89]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1172 : PLift (checkEntries (2^29300) r1172 = true) :=
  ⟨by decide +kernel⟩

def r1173 : List ℕ := [27, 953, 337, 1126, 2304, 2679, 1419, 1253, 301, 532, 2715, 3181, 1262, 257, 2248, 715, 482, 1589, 13, 418, 326, 2793, 637, 40, 2712]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1173 : PLift (checkEntries (2^29325) r1173 = true) :=
  ⟨by decide +kernel⟩

def r1174 : List ℕ := [201, 1423, 686, 268, 702, 423, 539, 1111, 688, 2868, 2298, 5691, 985, 1048, 758, 63, 4299, 116, 2469, 1333, 963, 911, 2887, 433, 316]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1174 : PLift (checkEntries (2^29350) r1174 = true) :=
  ⟨by decide +kernel⟩

def r1175 : List ℕ := [333, 370, 913, 473, 75, 791, 1152, 682, 2938, 2059, 585, 86, 878, 702, 454, 535, 573, 1537, 568, 1110, 1727, 537, 4132, 282, 1510]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1175 : PLift (checkEntries (2^29375) r1175 = true) :=
  ⟨by decide +kernel⟩

def r1176 : List ℕ := [1230, 667, 644, 354, 225, 400, 446, 419, 959, 49, 572, 299, 278, 819, 698, 188, 1112, 273, 107, 1177, 1942, 172, 949, 3209, 519]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1176 : PLift (checkEntries (2^29400) r1176 = true) :=
  ⟨by decide +kernel⟩

def r1177 : List ℕ := [5793, 1712, 223, 370, 415, 609, 74, 937, 840, 1526, 1320, 3349, 124, 398, 886, 1892, 1321, 1249, 620, 343, 1655, 2632, 1464, 4055, 3650]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1177 : PLift (checkEntries (2^29425) r1177 = true) :=
  ⟨by decide +kernel⟩

def r1178 : List ℕ := [288, 2085, 313, 1053, 1149, 848, 4690, 1064, 461, 623, 3137, 323, 45, 1092, 474, 14, 590, 1440, 715, 60, 243, 10, 172, 807, 829]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1178 : PLift (checkEntries (2^29450) r1178 = true) :=
  ⟨by decide +kernel⟩

def r1179 : List ℕ := [168, 369, 287, 4668, 2532, 762, 2055, 708, 349, 1519, 3779, 1631, 541, 1896, 1225, 1278, 3063, 624, 2283, 163, 101, 470, 240, 154, 972]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1179 : PLift (checkEntries (2^29475) r1179 = true) :=
  ⟨by decide +kernel⟩

def r1180 : List ℕ := [89, 1192, 472, 818, 1255, 875, 1239, 1359, 1626, 1999, 2110, 1409, 1037, 2050, 208, 4833, 2280, 359, 1436, 123, 2036, 1136, 2435, 472, 714]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1180 : PLift (checkEntries (2^29500) r1180 = true) :=
  ⟨by decide +kernel⟩

def r1181 : List ℕ := [4593, 139, 3, 256, 77, 572, 2272, 44, 1169, 1083, 206, 223, 406, 1367, 3794, 2, 1082, 28, 182, 860, 1184, 2435, 228, 200, 269]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1181 : PLift (checkEntries (2^29525) r1181 = true) :=
  ⟨by decide +kernel⟩

def r1182 : List ℕ := [3113, 95, 29, 0, 2056, 2641, 807, 1844, 1253, 1814, 144, 160, 742, 6288, 41, 2474, 461, 3232, 753, 1643, 4128, 483, 572, 2073, 326]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1182 : PLift (checkEntries (2^29550) r1182 = true) :=
  ⟨by decide +kernel⟩

def r1183 : List ℕ := [412, 1578, 1086, 316, 476, 2396, 268, 674, 292, 919, 181, 305, 743, 676, 152, 2115, 21, 671, 417, 877, 72, 438, 23, 970, 1620]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1183 : PLift (checkEntries (2^29575) r1183 = true) :=
  ⟨by decide +kernel⟩

def r1184 : List ℕ := [5361, 762, 2675, 158, 15, 1179, 1816, 578, 1813, 723, 3504, 1926, 44, 1650, 502, 114, 734, 1485, 481, 1808, 56, 277, 2777, 103, 2423]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1184 : PLift (checkEntries (2^29600) r1184 = true) :=
  ⟨by decide +kernel⟩

def r1185 : List ℕ := [1930, 1950, 367, 566, 803, 13, 1062, 596, 413, 25, 793, 1057, 2417, 112, 288, 27, 1180, 1663, 3133, 622, 290, 1320, 1121, 2675, 3764]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1185 : PLift (checkEntries (2^29625) r1185 = true) :=
  ⟨by decide +kernel⟩

def r1186 : List ℕ := [1114, 712, 2716, 199, 1185, 1525, 1450, 657, 2019, 5635, 689, 452, 438, 539, 148, 839, 1323, 203, 3120, 402, 2219, 667, 1116, 2578, 239]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1186 : PLift (checkEntries (2^29650) r1186 = true) :=
  ⟨by decide +kernel⟩

def r1187 : List ℕ := [2103, 1043, 1510, 211, 2776, 13, 1216, 530, 2378, 27, 8, 634, 800, 1255, 238, 794, 762, 525, 80, 1344, 924, 5181, 711, 898, 769]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1187 : PLift (checkEntries (2^29675) r1187 = true) :=
  ⟨by decide +kernel⟩

def r1188 : List ℕ := [53, 304, 645, 1335, 1120, 1152, 2608, 384, 42, 2999, 248, 104, 1762, 2716, 236, 1347, 759, 2336, 848, 605, 1001, 215, 5316, 1687, 1874]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1188 : PLift (checkEntries (2^29700) r1188 = true) :=
  ⟨by decide +kernel⟩

def r1189 : List ℕ := [1630, 676, 2750, 236, 40, 2273, 126, 3471, 979, 238, 2148, 458, 8644, 357, 947, 209, 176, 884, 1237, 1082, 302, 2857, 817, 87, 19]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1189 : PLift (checkEntries (2^29725) r1189 = true) :=
  ⟨by decide +kernel⟩

def r1190 : List ℕ := [681, 2704, 2697, 103, 867, 4675, 698, 342, 739, 2195, 744, 546, 309, 295, 3656, 473, 307, 99, 850, 13, 211, 2559, 350, 5377, 109]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1190 : PLift (checkEntries (2^29750) r1190 = true) :=
  ⟨by decide +kernel⟩

def r1191 : List ℕ := [2611, 558, 576, 2879, 148, 1280, 94, 2335, 52, 2265, 150, 109, 1299, 783, 1502, 638, 63, 236, 4446, 165, 88, 38, 308, 2846, 886]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1191 : PLift (checkEntries (2^29775) r1191 = true) :=
  ⟨by decide +kernel⟩

def r1192 : List ℕ := [167, 252, 128, 1389, 1260, 2447, 884, 314, 1186, 697, 2209, 133, 1346, 1553, 343, 142, 182, 959, 243, 3092, 5354, 305, 905, 664, 1201]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1192 : PLift (checkEntries (2^29800) r1192 = true) :=
  ⟨by decide +kernel⟩

def r1193 : List ℕ := [2731, 1444, 4490, 505, 1809, 3220, 2712, 751, 2080, 270, 45, 400, 123, 441, 561, 1496, 545, 199, 4865, 1676, 3616, 522, 602, 519, 168]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1193 : PLift (checkEntries (2^29825) r1193 = true) :=
  ⟨by decide +kernel⟩

def r1194 : List ℕ := [1352, 325, 3866, 688, 406, 777, 906, 42, 539, 871, 4428, 1233, 908, 142, 1364, 668, 1980, 90, 58, 1087, 160, 2300, 249, 4587, 1537]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1194 : PLift (checkEntries (2^29850) r1194 = true) :=
  ⟨by decide +kernel⟩

def r1195 : List ℕ := [1604, 291, 1490, 471, 823, 1920, 153, 461, 20, 286, 389, 756, 1759, 534, 75, 980, 1084, 952, 5016, 962, 67, 748, 50, 32, 188]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1195 : PLift (checkEntries (2^29875) r1195 = true) :=
  ⟨by decide +kernel⟩

def r1196 : List ℕ := [1377, 120, 117, 9, 1213, 1479, 154, 279, 966, 673, 3432, 2834, 94, 281, 810, 8, 629, 1959, 1038, 991, 1296, 874, 2363, 868, 1040]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1196 : PLift (checkEntries (2^29900) r1196 = true) :=
  ⟨by decide +kernel⟩

def r1197 : List ℕ := [259, 2565, 1535, 1226, 209, 556, 800, 291, 1195, 1227, 2476, 44, 504, 1344, 482, 179, 63, 3633, 364, 701, 371, 1571, 1466, 2406, 888]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1197 : PLift (checkEntries (2^29925) r1197 = true) :=
  ⟨by decide +kernel⟩

def r1198 : List ℕ := [442, 2795, 1716, 437, 3500, 228, 1164, 190, 125, 792, 828, 569, 626, 356, 486, 1062, 939, 78, 2853, 231, 421, 427, 2712, 1024, 38]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1198 : PLift (checkEntries (2^29950) r1198 = true) :=
  ⟨by decide +kernel⟩

def r1199 : List ℕ := [2791, 763, 218, 1011, 214, 401, 2334, 190, 1651, 811, 92, 1232, 266, 1317, 821, 326, 730, 686, 2451, 1108, 980, 251, 1256, 545, 2420]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1199 : PLift (checkEntries (2^29975) r1199 = true) :=
  ⟨by decide +kernel⟩

def r1200 : List ℕ := [1953, 453, 1020, 590, 368, 324, 780, 790, 1727, 33, 570, 1045, 551, 1316, 2042, 2205, 263, 1047, 299, 2292, 998, 1413, 223, 393, 2216]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1200 : PLift (checkEntries (2^30000) r1200 = true) :=
  ⟨by decide +kernel⟩

def r1201 : List ℕ := [4128, 118, 722, 2771, 170, 554, 2667, 909, 3255, 421, 1483, 1156, 2376, 197, 1109, 2, 4344, 1081, 938, 312, 1604, 739, 895, 687, 241]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1201 : PLift (checkEntries (2^30025) r1201 = true) :=
  ⟨by decide +kernel⟩

def r1202 : List ℕ := [1160, 995, 741, 2016, 4545, 116, 1402, 1608, 968, 3826, 2558, 1477, 190, 521, 3606, 252, 393, 470, 838, 55, 3943, 1405, 3699, 1202, 1804]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1202 : PLift (checkEntries (2^30050) r1202 = true) :=
  ⟨by decide +kernel⟩

def r1203 : List ℕ := [1544, 2632, 1555, 1757, 234, 472, 147, 8, 1390, 2150, 624, 2184, 796, 806, 908, 810, 277, 3910, 336, 951, 2345, 363, 1601, 163, 480]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1203 : PLift (checkEntries (2^30075) r1203 = true) :=
  ⟨by decide +kernel⟩

def r1204 : List ℕ := [150, 222, 213, 2368, 1759, 240, 870, 1539, 1321, 1014, 1630, 437, 500, 268, 843, 38, 914, 1416, 1618, 220, 780, 19, 2240, 1417, 135]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1204 : PLift (checkEntries (2^30100) r1204 = true) :=
  ⟨by decide +kernel⟩

def r1205 : List ℕ := [662, 2652, 448, 2242, 2107, 559, 2601, 858, 1395, 819, 1445, 1759, 1240, 660, 140, 130, 1490, 1388, 3120, 112, 241, 1095, 475, 329, 1290]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1205 : PLift (checkEntries (2^30125) r1205 = true) :=
  ⟨by decide +kernel⟩

def r1206 : List ℕ := [430, 986, 205, 414, 157, 2402, 590, 167, 496, 416, 21, 3523, 55, 87, 344, 555, 772, 669, 1170, 119, 2937, 528, 965, 1581, 3451]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1206 : PLift (checkEntries (2^30150) r1206 = true) :=
  ⟨by decide +kernel⟩

def r1207 : List ℕ := [121, 80, 1698, 967, 450, 546, 533, 1318, 1385, 200, 786, 674, 1787, 1688, 69, 1064, 3436, 755, 835, 1092, 2736, 738, 276, 21, 543]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1207 : PLift (checkEntries (2^30175) r1207 = true) :=
  ⟨by decide +kernel⟩

def r1208 : List ℕ := [472, 343, 448, 130, 606, 928, 424, 233, 329, 1004, 347, 803, 548, 235, 494, 243, 4, 163, 66, 517, 157, 1312, 1864, 1542, 439]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1208 : PLift (checkEntries (2^30200) r1208 = true) :=
  ⟨by decide +kernel⟩

def r1209 : List ℕ := [103, 1203, 2854, 2143, 2949, 72, 1010, 122, 1663, 440, 1911, 1617, 517, 1984, 2363, 816, 2353, 906, 250, 597, 1511, 352, 1087, 1353, 1155]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1209 : PLift (checkEntries (2^30225) r1209 = true) :=
  ⟨by decide +kernel⟩

def r1210 : List ℕ := [61, 3542, 1397, 1972, 44, 164, 702, 613, 25, 2162, 1441, 3553, 190, 92, 3326, 1279, 1186, 15, 22, 373, 254, 645, 1046, 1443, 433]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1210 : PLift (checkEntries (2^30250) r1210 = true) :=
  ⟨by decide +kernel⟩

def r1211 : List ℕ := [2740, 1717, 2372, 2166, 4489, 4277, 3499, 261, 275, 1483, 226, 1780, 2238, 3327, 325, 172, 1127, 96, 1361, 3139, 212, 22, 749, 1395, 2287]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1211 : PLift (checkEntries (2^30275) r1211 = true) :=
  ⟨by decide +kernel⟩

def r1212 : List ℕ := [159, 5095, 586, 1466, 269, 666, 857, 599, 1171, 220, 179, 2623, 52, 370, 252, 1250, 730, 428, 408, 1453, 464, 2653, 53, 99, 2303]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1212 : PLift (checkEntries (2^30300) r1212 = true) :=
  ⟨by decide +kernel⟩

def r1213 : List ℕ := [2938, 435, 1448, 1874, 161, 442, 169, 360, 738, 323, 1275, 2084, 1213, 625, 461, 6868, 85, 2515, 1257, 2734, 35, 1676, 1941, 1353, 1299]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1213 : PLift (checkEntries (2^30325) r1213 = true) :=
  ⟨by decide +kernel⟩

def r1214 : List ℕ := [117, 331, 1229, 358, 222, 2582, 91, 954, 24, 2163, 1657, 331, 500, 671, 25, 1040, 1078, 364, 1411, 1550, 86, 426, 243, 758, 549]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1214 : PLift (checkEntries (2^30350) r1214 = true) :=
  ⟨by decide +kernel⟩

def r1215 : List ℕ := [657, 558, 3401, 481, 860, 1965, 324, 458, 1131, 1333, 1699, 2507, 318, 1434, 154, 440, 1363, 308, 91, 701, 484, 61, 501, 70, 934]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1215 : PLift (checkEntries (2^30375) r1215 = true) :=
  ⟨by decide +kernel⟩

def r1216 : List ℕ := [786, 1274, 2285, 2235, 2006, 1280, 1139, 29, 884, 136, 1015, 2120, 787, 67, 649, 3000, 114, 1360, 463, 1028, 146, 895, 116, 411, 1429]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1216 : PLift (checkEntries (2^30400) r1216 = true) :=
  ⟨by decide +kernel⟩

def r1217 : List ℕ := [729, 254, 1505, 301, 536, 1320, 1901, 374, 674, 261, 1053, 908, 136, 8, 252, 1634, 1434, 1395, 906, 1990, 1155, 4967, 179, 247, 1905]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1217 : PLift (checkEntries (2^30425) r1217 = true) :=
  ⟨by decide +kernel⟩

def r1218 : List ℕ := [128, 1837, 940, 85, 309, 946, 4689, 464, 100, 2908, 333, 774, 359, 1046, 400, 250, 1376, 68, 673, 911, 1505, 525, 2265, 1069, 596]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1218 : PLift (checkEntries (2^30450) r1218 = true) :=
  ⟨by decide +kernel⟩

def r1219 : List ℕ := [4849, 2292, 16, 229, 1002, 572, 340, 3869, 112, 1138, 691, 29, 16, 987, 2910, 1849, 1174, 131, 1200, 538, 1116, 2605, 3371, 487, 2038]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1219 : PLift (checkEntries (2^30475) r1219 = true) :=
  ⟨by decide +kernel⟩

def r1220 : List ℕ := [2184, 1248, 345, 212, 420, 649, 91, 491, 1424, 826, 621, 955, 537, 301, 146, 787, 1157, 317, 452, 413, 889, 574, 1746, 126, 116]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1220 : PLift (checkEntries (2^30500) r1220 = true) :=
  ⟨by decide +kernel⟩

def r1221 : List ℕ := [198, 352, 1633, 88, 1212, 739, 298, 525, 664, 1376, 179, 845, 300, 60, 1238, 2, 495, 1869, 302, 205, 258, 606, 1160, 808, 1049]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1221 : PLift (checkEntries (2^30525) r1221 = true) :=
  ⟨by decide +kernel⟩

def r1222 : List ℕ := [1039, 1413, 1132, 3113, 645, 179, 1061, 1414, 809, 1096, 2968, 860, 1022, 330, 765, 321, 522, 56, 367, 549, 520, 677, 3129, 633, 2749]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1222 : PLift (checkEntries (2^30550) r1222 = true) :=
  ⟨by decide +kernel⟩

def r1223 : List ℕ := [96, 136, 1485, 1070, 210, 1087, 98, 532, 921, 5, 633, 1278, 4516, 48, 604, 521, 658, 290, 733, 1247, 994, 1789, 946, 292, 2317]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1223 : PLift (checkEntries (2^30575) r1223 = true) :=
  ⟨by decide +kernel⟩

def r1224 : List ℕ := [1208, 2017, 345, 2005, 373, 637, 2052, 1397, 791, 237, 773, 1067, 726, 1937, 1082, 355, 1472, 1211, 142, 103, 1814, 488, 434, 150, 4265]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1224 : PLift (checkEntries (2^30600) r1224 = true) :=
  ⟨by decide +kernel⟩

def r1225 : List ℕ := [105, 1220, 490, 516, 750, 613, 155, 1245, 30, 1019, 751, 522, 1768, 926, 630, 200, 38, 2035, 1124, 1030, 464, 202, 4028, 2748, 526]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1225 : PLift (checkEntries (2^30625) r1225 = true) :=
  ⟨by decide +kernel⟩

def r1226 : List ℕ := [1170, 1091, 1114, 1605, 321, 396, 875, 707, 217, 652, 590, 192, 29, 791, 425, 544, 1686, 933, 216, 1456, 184, 639, 1191, 4974, 265]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1226 : PLift (checkEntries (2^30650) r1226 = true) :=
  ⟨by decide +kernel⟩

def r1227 : List ℕ := [1796, 1155, 2031, 274, 1743, 1952, 1565, 468, 1356, 289, 2079, 888, 97, 762, 1294, 519, 154, 2807, 238, 3732, 255, 1624, 186, 2005, 1563]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1227 : PLift (checkEntries (2^30675) r1227 = true) :=
  ⟨by decide +kernel⟩

def r1228 : List ℕ := [114, 1002, 2210, 510, 121, 3028, 1108, 1997, 1021, 209, 356, 715, 619, 233, 1126, 200, 66, 478, 564, 3049, 1441, 2412, 1799, 71, 4677]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1228 : PLift (checkEntries (2^30700) r1228 = true) :=
  ⟨by decide +kernel⟩

def r1229 : List ℕ := [48, 821, 689, 655, 1861, 344, 904, 315, 1270, 225, 1384, 565, 785, 1889, 394, 1291, 172, 14, 212, 2286, 396, 47, 238, 855, 214]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1229 : PLift (checkEntries (2^30725) r1229 = true) :=
  ⟨by decide +kernel⟩

def r1230 : List ℕ := [222, 56, 272, 3785, 993, 215, 1677, 77, 889, 228, 1099, 68, 805, 225, 1313, 331, 1629, 1613, 626, 1115, 503, 155, 1579, 625, 1740]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1230 : PLift (checkEntries (2^30750) r1230 = true) :=
  ⟨by decide +kernel⟩

def r1231 : List ℕ := [313, 214, 607, 1459, 1473, 1369, 4745, 1204, 417, 1772, 5215, 3019, 827, 241, 3976, 2664, 526, 259, 35, 620, 1193, 40, 378, 261, 1863]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1231 : PLift (checkEntries (2^30775) r1231 = true) :=
  ⟨by decide +kernel⟩

def r1232 : List ℕ := [1759, 1153, 1298, 2040, 1031, 242, 2845, 1910, 1592, 1047, 410, 14, 1376, 1075, 930, 1451, 1369, 16, 3679, 1841, 1350, 328, 296, 6, 378]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1232 : PLift (checkEntries (2^30800) r1232 = true) :=
  ⟨by decide +kernel⟩

def r1233 : List ℕ := [340, 287, 2468, 1095, 1074, 469, 328, 2621, 2618, 687, 1474, 13, 1671, 682, 380, 180, 107, 4691, 462, 3422, 4799, 7, 1368, 175, 6661]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1233 : PLift (checkEntries (2^30825) r1233 = true) :=
  ⟨by decide +kernel⟩

def r1234 : List ℕ := [943, 2621, 435, 161, 114, 444, 248, 895, 366, 2936, 116, 639, 198, 843, 42, 528, 829, 1281, 526, 3141, 1181, 1090, 316, 1723, 1021]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1234 : PLift (checkEntries (2^30850) r1234 = true) :=
  ⟨by decide +kernel⟩

def r1235 : List ℕ := [139, 2660, 2707, 959, 2101, 4112, 1285, 1918, 1522, 1311, 466, 90, 155, 2624, 384, 1192, 1017, 310, 2294, 260, 504, 398, 817, 155, 193]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1235 : PLift (checkEntries (2^30875) r1235 = true) :=
  ⟨by decide +kernel⟩

def r1236 : List ℕ := [1967, 753, 3040, 1355, 3985, 19, 652, 1619, 863, 1276, 3642, 2135, 654, 1246, 71, 1297, 2670, 122, 1152, 482, 1098, 550, 229, 543, 1042]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1236 : PLift (checkEntries (2^30900) r1236 = true) :=
  ⟨by decide +kernel⟩

def r1237 : List ℕ := [1398, 1104, 1448, 563, 1282, 2460, 334, 394, 329, 3173, 1037, 340, 426, 1874, 322, 1231, 1002, 564, 656, 6810, 376, 557, 832, 55, 123]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1237 : PLift (checkEntries (2^30925) r1237 = true) :=
  ⟨by decide +kernel⟩

def r1238 : List ℕ := [1817, 923, 167, 804, 1424, 1311, 357, 1087, 883, 1188, 606, 1312, 251, 1688, 184, 345, 289, 1771, 23, 88, 767, 174, 121, 111, 106]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1238 : PLift (checkEntries (2^30950) r1238 = true) :=
  ⟨by decide +kernel⟩

def r1239 : List ℕ := [848, 6516, 1103, 1363, 981, 753, 20, 1004, 403, 141, 1716, 754, 156, 225, 256, 1259, 1392, 3393, 860, 511, 163, 2066, 3023, 608, 1823]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1239 : PLift (checkEntries (2^30975) r1239 = true) :=
  ⟨by decide +kernel⟩

def r1240 : List ℕ := [1039, 355, 205, 1288, 2528, 40, 194, 1358, 1452, 293, 1749, 91, 520, 2553, 292, 1546, 29, 537, 357, 2127, 1651, 1290, 3616, 496, 464]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1240 : PLift (checkEntries (2^31000) r1240 = true) :=
  ⟨by decide +kernel⟩

def r1241 : List ℕ := [1019, 8, 1443, 2319, 390, 2377, 1489, 120, 1000, 143, 535, 60, 1990, 822, 1488, 2, 1413, 1462, 203, 2589, 1291, 1107, 2332, 685, 606]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1241 : PLift (checkEntries (2^31025) r1241 = true) :=
  ⟨by decide +kernel⟩

def r1242 : List ℕ := [2095, 1171, 659, 76, 1458, 611, 1164, 2340, 325, 558, 511, 91, 842, 1569, 244, 3744, 2066, 135, 1093, 1140, 1047, 645, 254, 85, 1022]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1242 : PLift (checkEntries (2^31050) r1242 = true) :=
  ⟨by decide +kernel⟩

def r1243 : List ℕ := [224, 596, 351, 1913, 111, 42, 1447, 1178, 444, 2107, 575, 1482, 87, 2404, 2141, 348, 1451, 452, 240, 245, 2641, 2628, 1012, 4202, 1139]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1243 : PLift (checkEntries (2^31075) r1243 = true) :=
  ⟨by decide +kernel⟩

def r1244 : List ℕ := [10, 2011, 821, 574, 1216, 1455, 928, 177, 1158, 78, 371, 1251, 176, 2126, 564, 449, 880, 397, 667, 1948, 995, 3186, 125, 1053, 705]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1244 : PLift (checkEntries (2^31100) r1244 = true) :=
  ⟨by decide +kernel⟩

def r1245 : List ℕ := [1021, 85, 730, 1547, 500, 868, 574, 155, 2188, 883, 552, 4936, 178, 1408, 2539, 1144, 1192, 1043, 913, 1631, 277, 1516, 816, 1973, 603]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1245 : PLift (checkEntries (2^31125) r1245 = true) :=
  ⟨by decide +kernel⟩

def r1246 : List ℕ := [5612, 552, 435, 1119, 252, 36, 268, 165, 1256, 1072, 4340, 127, 1805, 411, 612, 257, 3020, 111, 947, 1097, 2206, 339, 3590, 41, 508]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1246 : PLift (checkEntries (2^31150) r1246 = true) :=
  ⟨by decide +kernel⟩

def r1247 : List ℕ := [1294, 1409, 2485, 201, 2159, 1668, 120, 472, 705, 1318, 1430, 1596, 1247, 83, 764, 1934, 3452, 1150, 913, 1958, 35, 2114, 813, 1309, 286]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1247 : PLift (checkEntries (2^31175) r1247 = true) :=
  ⟨by decide +kernel⟩

def r1248 : List ℕ := [4126, 1285, 2199, 987, 114, 917, 2164, 7172, 1550, 295, 1140, 1977, 1955, 702, 455, 1154, 827, 4146, 1243, 2041, 9, 471, 907, 1402, 1652]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1248 : PLift (checkEntries (2^31200) r1248 = true) :=
  ⟨by decide +kernel⟩

def r1249 : List ℕ := [1463, 376, 614, 103, 2296, 3415, 715, 3130, 223, 1273, 465, 69, 717, 112, 2485, 81, 355, 5511, 567, 77, 93, 1992, 2780, 492, 662]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1249 : PLift (checkEntries (2^31225) r1249 = true) :=
  ⟨by decide +kernel⟩

def r1250 : List ℕ := [472, 1771, 3477, 83, 546, 1075, 1626, 1109, 1371, 1053, 2024, 2633, 1233, 2183, 2040, 266, 479, 723, 114, 889, 582, 267, 2219, 366, 2803]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1250 : PLift (checkEntries (2^31250) r1250 = true) :=
  ⟨by decide +kernel⟩

def r1251 : List ℕ := [415, 584, 1444, 2795, 2681, 500, 1365, 684, 320, 2293, 795, 644, 385, 237, 424, 2966, 49, 1248, 3, 81, 811, 1031, 217, 271, 322]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1251 : PLift (checkEntries (2^31275) r1251 = true) :=
  ⟨by decide +kernel⟩

def r1252 : List ℕ := [1570, 1403, 3500, 2146, 451, 1628, 5627, 1010, 101, 274, 1333, 647, 176, 1223, 1982, 85, 41, 383, 594, 1576, 1510, 642, 832, 229, 542]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1252 : PLift (checkEntries (2^31300) r1252 = true) :=
  ⟨by decide +kernel⟩

def r1253 : List ℕ := [430, 1491, 636, 477, 383, 241, 274, 3789, 1257, 2208, 20, 1345, 790, 2722, 75, 939, 414, 12, 738, 485, 1119, 83, 197, 1925, 177]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1253 : PLift (checkEntries (2^31325) r1253 = true) :=
  ⟨by decide +kernel⟩

def r1254 : List ℕ := [977, 664, 1137, 3355, 330, 505, 2283, 536, 1231, 512, 1997, 1030, 833, 510, 770, 1048, 196, 1043, 2096, 2032, 25, 218, 761, 972, 111]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1254 : PLift (checkEntries (2^31350) r1254 = true) :=
  ⟨by decide +kernel⟩

def r1255 : List ℕ := [47, 23, 2278, 2515, 107, 813, 1493, 823, 282, 605, 227, 916, 1138, 1422, 1330, 413, 1148, 300, 496, 396, 412, 1703, 260, 1244, 141]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1255 : PLift (checkEntries (2^31375) r1255 = true) :=
  ⟨by decide +kernel⟩

def r1256 : List ℕ := [1236, 179, 244, 888, 367, 856, 1204, 112, 2002, 4245, 90, 5597, 74, 30, 57, 1305, 1097, 495, 972, 1266, 209, 3859, 1351, 135, 397]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1256 : PLift (checkEntries (2^31400) r1256 = true) :=
  ⟨by decide +kernel⟩

def r1257 : List ℕ := [183, 70, 5244, 1743, 1876, 2706, 715, 1078, 690, 1701, 2652, 214, 721, 627, 544, 8048, 2841, 194, 291, 33, 683, 277, 456, 2840, 2345]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1257 : PLift (checkEntries (2^31425) r1257 = true) :=
  ⟨by decide +kernel⟩

def r1258 : List ℕ := [2086, 315, 1040, 936, 322, 90, 1480, 460, 79, 62, 291, 1026, 725, 462, 5210, 64, 145, 500, 1025, 786, 1430, 161, 4515, 2261, 2849]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1258 : PLift (checkEntries (2^31450) r1258 = true) :=
  ⟨by decide +kernel⟩

def r1259 : List ℕ := [428, 98, 2400, 416, 1911, 247, 1041, 214, 2077, 270, 2831, 529, 164, 1342, 1436, 1256, 1032, 590, 123, 826, 781, 39, 393, 1270, 1295]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1259 : PLift (checkEntries (2^31475) r1259 = true) :=
  ⟨by decide +kernel⟩

def r1260 : List ℕ := [336, 3178, 4243, 1236, 406, 1849, 1037, 1120, 204, 54, 1408, 21, 344, 1928, 2204, 246, 1027, 1213, 178, 786, 497, 706, 37, 642, 857]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1260 : PLift (checkEntries (2^31500) r1260 = true) :=
  ⟨by decide +kernel⟩

def r1261 : List ℕ := [400, 541, 1032, 61, 422, 6497, 724, 3671, 515, 200, 2744, 1387, 472, 89, 468, 2, 1382, 584, 120, 1430, 44, 104, 613, 280, 785]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1261 : PLift (checkEntries (2^31525) r1261 = true) :=
  ⟨by decide +kernel⟩

def r1262 : List ℕ := [1418, 1665, 933, 3817, 463, 1518, 1083, 384, 594, 733, 745, 58, 1587, 774, 554, 3134, 105, 310, 1576, 2473, 1238, 1675, 1596, 2011, 2558]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1262 : PLift (checkEntries (2^31550) r1262 = true) :=
  ⟨by decide +kernel⟩

def r1263 : List ℕ := [1389, 777, 463, 3305, 259, 475, 3588, 2292, 1228, 1219, 7124, 80, 2195, 1683, 340, 148, 4424, 2135, 15, 1163, 1548, 51, 188, 1154, 65]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1263 : PLift (checkEntries (2^31575) r1263 = true) :=
  ⟨by decide +kernel⟩

def r1264 : List ℕ := [246, 312, 1112, 768, 304, 67, 1849, 2485, 1113, 1043, 725, 1819, 2594, 1093, 326, 816, 1404, 426, 2268, 2131, 387, 1745, 1697, 183, 1507]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1264 : PLift (checkEntries (2^31600) r1264 = true) :=
  ⟨by decide +kernel⟩

def r1265 : List ℕ := [787, 356, 1767, 1165, 868, 277, 864, 3315, 473, 1499, 990, 418, 707, 1909, 1766, 518, 3154, 275, 1057, 3241, 215, 259, 1968, 1348, 681]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1265 : PLift (checkEntries (2^31625) r1265 = true) :=
  ⟨by decide +kernel⟩

def r1266 : List ℕ := [352, 1182, 1885, 1091, 14, 1020, 653, 1276, 2237, 425, 2727, 687, 1660, 137, 777, 994, 709, 526, 1559, 545, 4074, 684, 2257, 452, 2412]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1266 : PLift (checkEntries (2^31650) r1266 = true) :=
  ⟨by decide +kernel⟩

def r1267 : List ℕ := [2173, 539, 1759, 1221, 1233, 1044, 534, 311, 320, 367, 308, 753, 1061, 254, 667, 985, 745, 1125, 611, 319, 2705, 145, 188, 927, 1367]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1267 : PLift (checkEntries (2^31675) r1267 = true) :=
  ⟨by decide +kernel⟩

def r1268 : List ℕ := [710, 3392, 2098, 502, 2294, 3388, 13, 458, 1930, 3428, 622, 1455, 2470, 2027, 1618, 410, 739, 497, 1529, 435, 915, 2620, 944, 33, 1989]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1268 : PLift (checkEntries (2^31700) r1268 = true) :=
  ⟨by decide +kernel⟩

def r1269 : List ℕ := [2447, 321, 2594, 257, 353, 457, 992, 2281, 1595, 396, 785, 241, 1668, 330, 208, 120, 6, 242, 526, 445, 256, 5444, 338, 293, 644]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1269 : PLift (checkEntries (2^31725) r1269 = true) :=
  ⟨by decide +kernel⟩

def r1270 : List ℕ := [964, 71, 49, 75, 1640, 17, 1902, 326, 422, 715, 1461, 212, 1054, 1682, 2798, 1158, 105, 905, 331, 1701, 1182, 3168, 762, 2102, 939]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1270 : PLift (checkEntries (2^31750) r1270 = true) :=
  ⟨by decide +kernel⟩

def r1271 : List ℕ := [4358, 815, 636, 1134, 3213, 694, 470, 1030, 1509, 287, 646, 2496, 1374, 263, 1970, 634, 5928, 7383, 1452, 2842, 126, 2184, 139, 1527, 1183]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1271 : PLift (checkEntries (2^31775) r1271 = true) :=
  ⟨by decide +kernel⟩

def r1272 : List ℕ := [1838, 1265, 3919, 927, 579, 1209, 1022, 524, 3370, 883, 803, 821, 2908, 283, 21, 1147, 805, 494, 541, 278, 208, 181, 568, 1153, 2078]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1272 : PLift (checkEntries (2^31800) r1272 = true) :=
  ⟨by decide +kernel⟩

def r1273 : List ℕ := [1209, 373, 833, 41, 16, 561, 1068, 646, 2193, 623, 141, 1108, 1069, 232, 223, 625, 796, 1024, 126, 379, 584, 769, 1565, 955, 760]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1273 : PLift (checkEntries (2^31825) r1273 = true) :=
  ⟨by decide +kernel⟩

def r1274 : List ℕ := [3072, 639, 1880, 1460, 1844, 854, 876, 1408, 2741, 1462, 1952, 1960, 878, 499, 178, 1896, 322, 944, 1249, 2818, 1476, 438, 503, 111, 331]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1274 : PLift (checkEntries (2^31850) r1274 = true) :=
  ⟨by decide +kernel⟩

def r1275 : List ℕ := [1836, 1354, 534, 17, 140, 193, 839, 430, 324, 4010, 1010, 393, 273, 2226, 763, 89, 1159, 15, 1481, 241, 1145, 76, 1647, 1879, 1057]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1275 : PLift (checkEntries (2^31875) r1275 = true) :=
  ⟨by decide +kernel⟩

def r1276 : List ℕ := [238, 1104, 470, 2759, 124, 99, 76, 273, 1734, 326, 976, 101, 903, 354, 2846, 2074, 2230, 2260, 360, 895, 2298, 797, 176, 572, 602]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1276 : PLift (checkEntries (2^31900) r1276 = true) :=
  ⟨by decide +kernel⟩

def r1277 : List ℕ := [1157, 959, 1627, 1735, 1173, 226, 68, 116, 2464, 603, 1285, 211, 378, 2767, 3221, 918, 2879, 1746, 768, 386, 712, 338, 2401, 625, 582]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1277 : PLift (checkEntries (2^31925) r1277 = true) :=
  ⟨by decide +kernel⟩

def r1278 : List ℕ := [1558, 210, 2865, 1501, 262, 1068, 2457, 766, 448, 1973, 495, 418, 615, 1526, 446, 3331, 9, 1066, 1555, 1338, 733, 654, 43, 82, 269]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1278 : PLift (checkEntries (2^31950) r1278 = true) :=
  ⟨by decide +kernel⟩

def r1279 : List ℕ := [175, 2014, 678, 708, 458, 891, 17, 721, 585, 1309, 1187, 74, 384, 324, 97, 2066, 274, 593, 685, 332, 164, 176, 127, 476, 1112]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1279 : PLift (checkEntries (2^31975) r1279 = true) :=
  ⟨by decide +kernel⟩

def r1280 : List ℕ := [60, 2416, 18, 196, 289, 700, 1512, 2418, 1431, 859, 2979, 97, 420, 223, 839, 528, 319, 1114, 800, 658, 1016, 1187, 168, 1882, 562]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1280 : PLift (checkEntries (2^32000) r1280 = true) :=
  ⟨by decide +kernel⟩

def r1281 : List ℕ := [1645, 232, 3, 1164, 1360, 192, 1319, 611, 73, 1731, 515, 194, 325, 354, 1553, 2, 271, 80, 410, 142, 733, 2120, 505, 1597, 563]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1281 : PLift (checkEntries (2^32025) r1281 = true) :=
  ⟨by decide +kernel⟩

def r1282 : List ℕ := [3162, 1061, 234, 490, 1119, 301, 1548, 1029, 811, 928, 1668, 1118, 213, 84, 1191, 451, 1866, 619, 1489, 1948, 1010, 1509, 1632, 175, 2978]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1282 : PLift (checkEntries (2^32050) r1282 = true) :=
  ⟨by decide +kernel⟩

def r1283 : List ℕ := [1450, 1381, 362, 73, 195, 548, 1945, 646, 1515, 291, 281, 1039, 760, 1322, 978, 844, 289, 1386, 115, 237, 242, 288, 421, 399, 675]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1283 : PLift (checkEntries (2^32075) r1283 = true) :=
  ⟨by decide +kernel⟩

def r1284 : List ℕ := [755, 1012, 1233, 2248, 28, 1822, 1294, 2009, 1617, 2328, 1938, 1705, 1644, 2574, 3536, 399, 3004, 83, 2191, 769, 2851, 665, 1671, 355, 880]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1284 : PLift (checkEntries (2^32100) r1284 = true) :=
  ⟨by decide +kernel⟩

def r1285 : List ℕ := [1992, 860, 1604, 1135, 894, 3365, 2480, 812, 648, 430, 462, 4468, 2271, 995, 1057, 398, 1341, 256, 1952, 560, 1289, 369, 1898, 173, 1186]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1285 : PLift (checkEntries (2^32125) r1285 = true) :=
  ⟨by decide +kernel⟩

def r1286 : List ℕ := [2091, 28, 590, 335, 267, 2269, 145, 2166, 755, 1046, 1395, 7125, 121, 2250, 2223, 1058, 3065, 115, 53, 197, 1734, 12, 474, 1448, 1474]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1286 : PLift (checkEntries (2^32150) r1286 = true) :=
  ⟨by decide +kernel⟩

def r1287 : List ℕ := [426, 85, 384, 272, 120, 1652, 2603, 359, 3332, 741, 122, 685, 1020, 1472, 616, 4426, 1068, 1113, 1149, 17, 617, 1362, 1304, 2365, 521]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1287 : PLift (checkEntries (2^32175) r1287 = true) :=
  ⟨by decide +kernel⟩

def r1288 : List ℕ := [3030, 23, 35, 1376, 2892, 74, 2722, 843, 544, 1924, 217, 2095, 456, 2787, 147, 1546, 917, 2151, 20, 428, 1765, 1884, 2225, 2526, 1280]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1288 : PLift (checkEntries (2^32200) r1288 = true) :=
  ⟨by decide +kernel⟩

def r1289 : List ℕ := [960, 3105, 1224, 123, 925, 27, 8, 441, 52, 124, 2398, 602, 870, 2091, 1141, 321, 1722, 182, 2159, 160, 965, 697, 307, 2037, 450]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1289 : PLift (checkEntries (2^32225) r1289 = true) :=
  ⟨by decide +kernel⟩

def r1290 : List ℕ := [390, 1084, 131, 747, 169, 52, 114, 36, 2092, 420, 499, 104, 369, 770, 1347, 3570, 1518, 2294, 79, 1471, 735, 1143, 2305, 33, 559]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1290 : PLift (checkEntries (2^32250) r1290 = true) :=
  ⟨by decide +kernel⟩

def r1291 : List ℕ := [1024, 1745, 102, 15, 2332, 1587, 1822, 919, 116, 3051, 2140, 376, 189, 1600, 1443, 1169, 2141, 759, 586, 2052, 599, 787, 3745, 249, 1209]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1291 : PLift (checkEntries (2^32275) r1291 = true) :=
  ⟨by decide +kernel⟩

def r1292 : List ℕ := [1198, 781, 45, 198, 369, 1093, 1604, 3127, 1429, 1403, 411, 105, 848, 260, 1045, 1442, 29, 2069, 810, 43, 2954, 268, 350, 1180, 1411]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1292 : PLift (checkEntries (2^32300) r1292 = true) :=
  ⟨by decide +kernel⟩

def r1293 : List ℕ := [713, 1164, 270, 1365, 746, 359, 817, 2732, 2044, 603, 319, 251, 4957, 88, 1925, 1646, 403, 2140, 751, 179, 1798, 4611, 877, 26, 629]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1293 : PLift (checkEntries (2^32325) r1293 = true) :=
  ⟨by decide +kernel⟩

def r1294 : List ℕ := [3810, 1049, 140, 3197, 734, 512, 267, 2474, 1337, 480, 249, 1433, 562, 359, 775, 74, 1357, 164, 355, 851, 725, 2890, 602, 166, 874]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1294 : PLift (checkEntries (2^32350) r1294 = true) :=
  ⟨by decide +kernel⟩

def r1295 : List ℕ := [1493, 1935, 4995, 171, 125, 1370, 951, 863, 1663, 1670, 1235, 2328, 1804, 711, 277, 12, 2925, 190, 300, 101, 343, 930, 77, 1862, 1070]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1295 : PLift (checkEntries (2^32375) r1295 = true) :=
  ⟨by decide +kernel⟩

def r1296 : List ℕ := [1905, 21, 1274, 384, 926, 2442, 4045, 199, 1496, 189, 1592, 2565, 2545, 1857, 81, 2241, 673, 1275, 185, 1306, 1749, 1850, 1086, 432, 2682]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1296 : PLift (checkEntries (2^32400) r1296 = true) :=
  ⟨by decide +kernel⟩

def r1297 : List ℕ := [1283, 363, 319, 1114, 504, 1207, 13, 818, 1581, 604, 179, 27, 47, 291, 1430, 605, 934, 567, 35, 727, 72, 901, 485, 984, 23]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1297 : PLift (checkEntries (2^32425) r1297 = true) :=
  ⟨by decide +kernel⟩

def r1298 : List ℕ := [481, 655, 2966, 1804, 535, 701, 9708, 446, 405, 477, 88, 684, 654, 1547, 127, 43, 335, 170, 47, 125, 129, 205, 101, 1164, 658]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1298 : PLift (checkEntries (2^32450) r1298 = true) :=
  ⟨by decide +kernel⟩

def r1299 : List ℕ := [754, 997, 186, 213, 44, 3653, 774, 330, 912, 215, 163, 923, 765, 68, 1699, 16, 79, 317, 3288, 785, 1071, 576, 518, 1643, 1037]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1299 : PLift (checkEntries (2^32475) r1299 = true) :=
  ⟨by decide +kernel⟩

def r1300 : List ℕ := [1211, 667, 606, 1041, 3568, 2468, 1907, 91, 1441, 283, 24, 103, 2210, 2248, 1732, 389, 2048, 705, 465, 1584, 1515, 2033, 2259, 366, 289]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1300 : PLift (checkEntries (2^32500) r1300 = true) :=
  ⟨by decide +kernel⟩

def r1301 : List ℕ := [502, 2701, 141, 40, 525, 1803, 197, 317, 374, 1983, 1265, 1915, 517, 2469, 905, 2, 779, 1401, 871, 298, 367, 656, 202, 705, 1057]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1301 : PLift (checkEntries (2^32525) r1301 = true) :=
  ⟨by decide +kernel⟩

def r1302 : List ℕ := [192, 1269, 2074, 460, 677, 607, 32, 3130, 478, 1124, 2914, 4741, 2363, 557, 1256, 635, 2804, 1432, 552, 2823, 628, 170, 2586, 569, 3702]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1302 : PLift (checkEntries (2^32550) r1302 = true) :=
  ⟨by decide +kernel⟩

def r1303 : List ℕ := [328, 5064, 2511, 849, 632, 323, 1643, 604, 242, 2204, 933, 3783, 562, 1252, 365, 7758, 2081, 387, 635, 1424, 15, 1788, 463, 389, 602]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1303 : PLift (checkEntries (2^32575) r1303 = true) :=
  ⟨by decide +kernel⟩

def r1304 : List ℕ := [670, 1003, 310, 2310, 764, 358, 2711, 503, 5, 1042, 766, 908, 700, 1634, 3350, 294, 466, 209, 1183, 120, 505, 348, 1912, 301, 59]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1304 : PLift (checkEntries (2^32600) r1304 = true) :=
  ⟨by decide +kernel⟩

def r1305 : List ℕ := [956, 5048, 119, 258, 2180, 61, 4216, 2038, 368, 2890, 1131, 419, 787, 108, 536, 1717, 722, 132, 467, 1206, 276, 1869, 354, 332, 18]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1305 : PLift (checkEntries (2^32625) r1305 = true) :=
  ⟨by decide +kernel⟩

def r1306 : List ℕ := [309, 3123, 4374, 83, 920, 929, 298, 42, 377, 1392, 650, 5569, 702, 1258, 386, 1848, 2708, 172, 1991, 888, 614, 70, 1235, 297, 2894]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1306 : PLift (checkEntries (2^32650) r1306 = true) :=
  ⟨by decide +kernel⟩

def r1307 : List ℕ := [442, 2758, 989, 3312, 255, 156, 2263, 2188, 206, 566, 2022, 2119, 2047, 2164, 690, 2394, 341, 787, 495, 902, 1228, 705, 135, 850, 733]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1307 : PLift (checkEntries (2^32675) r1307 = true) :=
  ⟨by decide +kernel⟩

def r1308 : List ℕ := [2707, 2453, 557, 137, 255, 167, 977, 1492, 1749, 582, 257, 1980, 1091, 302, 52, 210, 948, 1228, 1705, 943, 297, 1646, 112, 1044, 773]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1308 : PLift (checkEntries (2^32700) r1308 = true) :=
  ⟨by decide +kernel⟩

def r1309 : List ℕ := [216, 1961, 1080, 2285, 1798, 385, 23, 20, 325, 973, 589, 496, 1456, 330, 1032, 1234, 144, 12, 97, 785, 44, 1235, 416, 1409, 988]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1309 : PLift (checkEntries (2^32725) r1309 = true) :=
  ⟨by decide +kernel⟩

def r1310 : List ℕ := [3821, 1733, 264, 232, 549, 1210, 577, 821, 123, 475, 887, 2680, 161, 118, 444, 865, 1138, 3725, 814, 634, 864, 2258, 997, 1291, 900]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1310 : PLift (checkEntries (2^32750) r1310 = true) :=
  ⟨by decide +kernel⟩

def r1311 : List ℕ := [879, 430, 2191, 657, 1858, 847, 195, 3329, 2287, 211, 2308, 1575, 4110, 971, 1943, 737, 371, 1239, 23, 905, 1945, 1564, 1780, 211, 1467]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1311 : PLift (checkEntries (2^32775) r1311 = true) :=
  ⟨by decide +kernel⟩

def r1312 : List ℕ := [732, 1947, 642, 509, 348, 569, 122, 2427, 5893, 1488, 181, 2757, 115, 1188, 226, 552, 93, 704, 430, 538, 1240, 954, 232, 653, 1893]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1312 : PLift (checkEntries (2^32800) r1312 = true) :=
  ⟨by decide +kernel⟩

def r1313 : List ℕ := [189, 314, 547, 702, 53, 453, 1335, 401, 494, 1591, 1898, 372, 1032, 1733, 302, 353, 3501, 665, 280, 64, 1184, 158, 360, 340, 2152]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1313 : PLift (checkEntries (2^32825) r1313 = true) :=
  ⟨by decide +kernel⟩

def r1314 : List ℕ := [978, 365, 2106, 2522, 766, 935, 196, 376, 977, 1486, 1106, 560, 470, 378, 1915, 1533, 293, 223, 1195, 1079, 746, 2661, 1368, 1585, 1525]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1314 : PLift (checkEntries (2^32850) r1314 = true) :=
  ⟨by decide +kernel⟩

def r1315 : List ℕ := [363, 1256, 55, 412, 1922, 2141, 1038, 195, 515, 324, 14, 1132, 194, 1288, 782, 769, 512, 1644, 153, 324, 435, 775, 70, 2749, 1523]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1315 : PLift (checkEntries (2^32875) r1315 = true) :=
  ⟨by decide +kernel⟩

def r1316 : List ℕ := [1242, 1111, 1090, 310, 402, 750, 377, 2043, 1091, 205, 1749, 2567, 1544, 665, 1599, 645, 331, 617, 946, 151, 54, 348, 333, 2461, 943]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1316 : PLift (checkEntries (2^32900) r1316 = true) :=
  ⟨by decide +kernel⟩

def r1317 : List ℕ := [414, 1202, 1000, 982, 1333, 369, 312, 661, 886, 3850, 1502, 324, 1403, 2136, 1325, 1461, 200, 690, 182, 2227, 313, 324, 473, 1189, 2600]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1317 : PLift (checkEntries (2^32925) r1317 = true) :=
  ⟨by decide +kernel⟩

def r1318 : List ℕ := [1787, 266, 59, 1844, 230, 770, 974, 284, 1299, 672, 46, 1135, 1526, 286, 6093, 756, 388, 2680, 1105, 288, 1279, 194, 177, 1982, 2068]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1318 : PLift (checkEntries (2^32950) r1318 = true) :=
  ⟨by decide +kernel⟩

def r1319 : List ℕ := [1690, 145, 149, 409, 1083, 1618, 2197, 944, 402, 3139, 801, 602, 808, 1979, 425, 302, 5713, 142, 871, 764, 783, 1696, 666, 436, 1211]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1319 : PLift (checkEntries (2^32975) r1319 = true) :=
  ⟨by decide +kernel⟩

def r1320 : List ℕ := [1311, 473, 228, 5029, 329, 635, 1854, 997, 448, 411, 67, 2332, 217, 236, 1740, 737, 15, 2927, 671, 535, 2618, 1243, 3663, 513, 673]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1320 : PLift (checkEntries (2^33000) r1320 = true) :=
  ⟨by decide +kernel⟩

def r1321 : List ℕ := [204, 2009, 540, 351, 893, 1119, 53, 3077, 22, 353, 1088, 2940, 875, 900, 3881, 2, 463, 180, 1288, 1920, 2041, 1579, 934, 4393, 785]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1321 : PLift (checkEntries (2^33025) r1321 = true) :=
  ⟨by decide +kernel⟩

def r1322 : List ℕ := [411, 1092, 1719, 25, 1204, 604, 1361, 300, 1901, 344, 1514, 577, 744, 1692, 882, 425, 6, 2638, 4142, 676, 781, 427, 13, 824, 2326]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1322 : PLift (checkEntries (2^33050) r1322 = true) :=
  ⟨by decide +kernel⟩

def r1323 : List ℕ := [942, 51, 741, 714, 826, 179, 1168, 157, 1681, 716, 628, 1167, 279, 11, 37, 1328, 3665, 250, 955, 500, 1479, 41, 1180, 161, 21]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1323 : PLift (checkEntries (2^33075) r1323 = true) :=
  ⟨by decide +kernel⟩

def r1324 : List ℕ := [247, 107, 1154, 1302, 238, 615, 830, 977, 1846, 1161, 4288, 883, 606, 589, 221, 672, 1341, 431, 181, 438, 3023, 161, 1276, 3393, 2240]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1324 : PLift (checkEntries (2^33100) r1324 = true) :=
  ⟨by decide +kernel⟩

def r1325 : List ℕ := [987, 1346, 878, 89, 92, 978, 846, 2801, 1456, 2540, 275, 400, 2054, 1452, 336, 441, 2191, 996, 348, 2329, 1821, 239, 2341, 1588, 993]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1325 : PLift (checkEntries (2^33125) r1325 = true) :=
  ⟨by decide +kernel⟩

def r1326 : List ℕ := [1752, 476, 264, 2534, 733, 1874, 1031, 536, 297, 1055, 464, 2116, 425, 3108, 2483, 434, 2169, 287, 1151, 1240, 212, 226, 1368, 1496, 305]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1326 : PLift (checkEntries (2^33150) r1326 = true) :=
  ⟨by decide +kernel⟩

def r1327 : List ℕ := [14, 429, 472, 435, 1050, 1730, 758, 1115, 2662, 2223, 826, 1281, 2702, 177, 459, 623, 556, 5099, 1629, 723, 9, 245, 2816, 317, 542]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1327 : PLift (checkEntries (2^33175) r1327 = true) :=
  ⟨by decide +kernel⟩

def r1328 : List ℕ := [677, 385, 435, 80, 871, 1016, 212, 209, 722, 1081, 1010, 7, 214, 129, 1504, 1009, 405, 1089, 1946, 1691, 3617, 857, 1007, 1404, 27]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1328 : PLift (checkEntries (2^33200) r1328 = true) :=
  ⟨by decide +kernel⟩

def r1329 : List ℕ := [390, 147, 267, 698, 318, 856, 1320, 2050, 474, 1737, 230, 675, 2678, 520, 863, 565, 407, 418, 160, 1430, 94, 567, 564, 98, 485]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1329 : PLift (checkEntries (2^33225) r1329 = true) :=
  ⟨by decide +kernel⟩

def r1330 : List ℕ := [474, 90, 164, 390, 6301, 933, 241, 570, 1434, 1832, 869, 1419, 1084, 348, 1176, 1570, 409, 121, 25, 1719, 57, 1479, 552, 276, 2345]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1330 : PLift (checkEntries (2^33250) r1330 = true) :=
  ⟨by decide +kernel⟩

def r1331 : List ℕ := [974, 177, 2569, 424, 1637, 296, 60, 1730, 945, 275, 680, 101, 1400, 777, 2550, 1182, 1221, 989, 69, 218, 1173, 494, 581, 87, 345]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1331 : PLift (checkEntries (2^33275) r1331 = true) :=
  ⟨by decide +kernel⟩

def r1332 : List ℕ := [2523, 1312, 2557, 684, 2279, 406, 108, 3806, 309, 2118, 176, 318, 2250, 2092, 1426, 2541, 471, 2201, 4532, 114, 768, 676, 2076, 21, 1721]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1332 : PLift (checkEntries (2^33300) r1332 = true) :=
  ⟨by decide +kernel⟩

def r1333 : List ℕ := [749, 1125, 125, 817, 200, 2137, 1690, 947, 1358, 329, 1460, 1390, 243, 2439, 3939, 531, 2886, 412, 2821, 1006, 187, 1407, 1613, 3484, 2112]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1333 : PLift (checkEntries (2^33325) r1333 = true) :=
  ⟨by decide +kernel⟩

def r1334 : List ℕ := [50, 107, 337, 731, 1236, 508, 816, 2200, 545, 293, 1382, 368, 1429, 58, 893, 1007, 1964, 1272, 2044, 1433, 3009, 88, 1538, 1988, 645]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1334 : PLift (checkEntries (2^33350) r1334 = true) :=
  ⟨by decide +kernel⟩

def r1335 : List ℕ := [2362, 3488, 89, 1540, 79, 1504, 979, 34, 612, 1756, 253, 2029, 1447, 2094, 320, 88, 389, 675, 965, 686, 559, 1129, 391, 2995, 240]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1335 : PLift (checkEntries (2^33375) r1335 = true) :=
  ⟨by decide +kernel⟩

def r1336 : List ℕ := [1175, 885, 76, 186, 1116, 1010, 2003, 1042, 922, 480, 3930, 2708, 2333, 3401, 541, 2245, 1804, 24, 91, 1329, 3269, 420, 1311, 145, 647]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1336 : PLift (checkEntries (2^33400) r1336 = true) :=
  ⟨by decide +kernel⟩

def r1337 : List ℕ := [227, 739, 1488, 2345, 4009, 911, 2274, 606, 1001, 1955, 2862, 466, 675, 158, 1207, 1583, 393, 9, 372, 989, 252, 208, 594, 675, 651]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1337 : PLift (checkEntries (2^33425) r1337 = true) :=
  ⟨by decide +kernel⟩

def r1338 : List ℕ := [980, 254, 1316, 5678, 5651, 682, 146, 432, 665, 1400, 464, 209, 3539, 549, 1555, 160, 1665, 3116, 1328, 993, 141, 2981, 349, 407, 2433]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1338 : PLift (checkEntries (2^33450) r1338 = true) :=
  ⟨by decide +kernel⟩

def r1339 : List ℕ := [366, 306, 50, 85, 251, 930, 171, 4958, 837, 1215, 253, 481, 2729, 1113, 996, 868, 551, 327, 1014, 424, 91, 482, 15, 1140, 480]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1339 : PLift (checkEntries (2^33475) r1339 = true) :=
  ⟨by decide +kernel⟩

def r1340 : List ℕ := [2036, 956, 379, 673, 2339, 1195, 1010, 212, 1937, 995, 319, 393, 780, 560, 324, 109, 846, 50, 407, 1945, 326, 4986, 978, 596, 131]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1340 : PLift (checkEntries (2^33500) r1340 = true) :=
  ⟨by decide +kernel⟩

def r1341 : List ℕ := [277, 463, 869, 147, 1903, 1341, 48, 669, 946, 1779, 971, 1342, 50, 110, 480, 2, 1380, 1153, 3764, 77, 1533, 294, 2947, 1170, 4342]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1341 : PLift (checkEntries (2^33525) r1341 = true) :=
  ⟨by decide +kernel⟩

def r1342 : List ℕ := [3864, 846, 129, 1372, 1770, 684, 109, 3491, 1612, 15, 368, 197, 125, 1734, 461, 364, 1186, 1174, 311, 566, 425, 586, 711, 1656, 1712]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1342 : PLift (checkEntries (2^33550) r1342 = true) :=
  ⟨by decide +kernel⟩

def r1343 : List ℕ := [263, 689, 240, 1250, 727, 60, 823, 255, 2562, 1402, 6974, 1609, 825, 188, 456, 3348, 528, 42, 93, 2506, 140, 318, 1539, 1281, 716]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1343 : PLift (checkEntries (2^33575) r1343 = true) :=
  ⟨by decide +kernel⟩

def r1344 : List ℕ := [1292, 1721, 275, 451, 3361, 1082, 2185, 25, 85, 112, 987, 947, 488, 2463, 4187, 1326, 2408, 430, 1152, 2312, 403, 1352, 471, 902, 1242]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1344 : PLift (checkEntries (2^33600) r1344 = true) :=
  ⟨by decide +kernel⟩

def r1345 : List ℕ := [261, 1365, 869, 2307, 13, 881, 401, 985, 154, 37, 744, 932, 98, 169, 785, 142, 462, 1793, 258, 1687, 923, 1918, 1852, 231, 804]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1345 : PLift (checkEntries (2^33625) r1345 = true) :=
  ⟨by decide +kernel⟩

def r1346 : List ℕ := [1739, 27, 284, 415, 679, 469, 1023, 261, 403, 579, 783, 117, 2213, 816, 405, 691, 1812, 617, 2111, 4532, 565, 57, 710, 441, 1060]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1346 : PLift (checkEntries (2^33650) r1346 = true) :=
  ⟨by decide +kernel⟩

def r1347 : List ℕ := [1694, 271, 624, 474, 2911, 141, 2793, 1501, 1865, 3451, 463, 19, 4716, 860, 12, 30, 102, 215, 167, 650, 13, 691, 930, 818, 681]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1347 : PLift (checkEntries (2^33675) r1347 = true) :=
  ⟨by decide +kernel⟩

def r1348 : List ℕ := [1142, 420, 2065, 191, 672, 1867, 322, 429, 500, 193, 673, 1935, 586, 1407, 812, 931, 1454, 601, 492, 885, 111, 284, 775, 235, 1066]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1348 : PLift (checkEntries (2^33700) r1348 = true) :=
  ⟨by decide +kernel⟩

def r1349 : List ℕ := [560, 481, 852, 781, 688, 929, 753, 664, 628, 2852, 2635, 79, 397, 223, 2490, 1685, 702, 942, 189, 587, 1016, 321, 365, 1338, 1973]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1349 : PLift (checkEntries (2^33725) r1349 = true) :=
  ⟨by decide +kernel⟩

def r1350 : List ℕ := [649, 2152, 370, 462, 2382, 26, 920, 1075, 1048, 1000, 2938, 283, 196, 2850, 1658, 262, 194, 285, 198, 9521, 1248, 4482, 68, 261, 38]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1350 : PLift (checkEntries (2^33750) r1350 = true) :=
  ⟨by decide +kernel⟩

def r1351 : List ℕ := [3274, 1605, 425, 1290, 80, 782, 605, 268, 386, 404, 1430, 95, 576, 1377, 1038, 313, 545, 2608, 3, 65, 354, 557, 1897, 336, 5]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1351 : PLift (checkEntries (2^33775) r1351 = true) :=
  ⟨by decide +kernel⟩

def r1352 : List ℕ := [199, 1147, 50, 1100, 55, 2714, 812, 212, 1702, 437, 173, 285, 110, 214, 121, 453, 37, 92, 2009, 1023, 267, 620, 2268, 251, 953]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1352 : PLift (checkEntries (2^33800) r1352 = true) :=
  ⟨by decide +kernel⟩

def r1353 : List ℕ := [1116, 1301, 1017, 129, 302, 2850, 148, 3918, 555, 1102, 1416, 2221, 1009, 1299, 2522, 1349, 2302, 3403, 1643, 83, 4293, 1591, 1802, 286, 492]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1353 : PLift (checkEntries (2^33825) r1353 = true) :=
  ⟨by decide +kernel⟩

def r1354 : List ℕ := [168, 1737, 89, 1238, 1904, 816, 326, 2475, 390, 2043, 599, 894, 3636, 77, 33, 863, 1136, 1035, 1779, 694, 1030, 640, 1528, 28, 2194]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1354 : PLift (checkEntries (2^33850) r1354 = true) :=
  ⟨by decide +kernel⟩

def r1355 : List ℕ := [416, 863, 254, 639, 4, 680, 418, 14, 210, 855, 570, 682, 56, 618, 1790, 313, 2639, 819, 3171, 939, 294, 53, 1113, 392, 975]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1355 : PLift (checkEntries (2^33875) r1355 = true) :=
  ⟨by decide +kernel⟩

def r1356 : List ℕ := [132, 51, 1271, 97, 462, 1335, 7, 237, 1126, 1023, 1345, 1008, 709, 872, 1128, 210, 96, 506, 316, 2674, 54, 819, 1354, 1064, 1986]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1356 : PLift (checkEntries (2^33900) r1356 = true) :=
  ⟨by decide +kernel⟩

def r1357 : List ℕ := [3487, 134, 702, 326, 804, 2988, 406, 875, 195, 290, 285, 1153, 760, 496, 1276, 805, 750, 35, 215, 94, 2880, 887, 752, 589, 2937]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1357 : PLift (checkEntries (2^33925) r1357 = true) :=
  ⟨by decide +kernel⟩

def r1358 : List ℕ := [109, 131, 1731, 1076, 4, 1060, 1498, 2206, 766, 166, 956, 757, 808, 661, 570, 876, 226, 4295, 1011, 315, 290, 3025, 207, 2209, 2314]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1358 : PLift (checkEntries (2^33950) r1358 = true) :=
  ⟨by decide +kernel⟩

def r1359 : List ℕ := [317, 339, 2949, 1792, 665, 15, 457, 1005, 1157, 540, 254, 846, 1580, 1592, 869, 146, 1703, 299, 82, 50, 2117, 622, 1190, 541, 2015]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1359 : PLift (checkEntries (2^33975) r1359 = true) :=
  ⟨by decide +kernel⟩

def r1360 : List ℕ := [2912, 4036, 122, 3119, 108, 1238, 1438, 306, 801, 76, 110, 1697, 2597, 628, 593, 1060, 366, 816, 639, 913, 3319, 1159, 3709, 504, 515]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1360 : PLift (checkEntries (2^34000) r1360 = true) :=
  ⟨by decide +kernel⟩

def r1361 : List ℕ := [57, 3341, 3856, 2557, 506, 49, 381, 2348, 4592, 158, 1155, 103, 612, 2751, 312, 2, 2262, 150, 598, 3304, 1231, 237, 3543, 19, 114]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1361 : PLift (checkEntries (2^34025) r1361 = true) :=
  ⟨by decide +kernel⟩

def r1362 : List ℕ := [1158, 791, 3671, 4186, 1241, 116, 1574, 243, 2415, 1232, 105, 45, 121, 176, 296, 1442, 267, 868, 1725, 408, 184, 748, 652, 1018, 578]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1362 : PLift (checkEntries (2^34050) r1362 = true) :=
  ⟨by decide +kernel⟩

def r1363 : List ℕ := [1256, 283, 1921, 703, 2987, 1496, 2886, 599, 2925, 756, 2646, 144, 1055, 1463, 240, 758, 324, 502, 3499, 3223, 190, 1770, 587, 503, 49]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1363 : PLift (checkEntries (2^34075) r1363 = true) :=
  ⟨by decide +kernel⟩

def r1364 : List ℕ := [1071, 2005, 656, 697, 1359, 756, 231, 325, 1388, 22, 78, 1038, 1046, 2210, 402, 1044, 5360, 1763, 5562, 584, 1147, 1202, 2939, 239, 1548]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1364 : PLift (checkEntries (2^34100) r1364 = true) :=
  ⟨by decide +kernel⟩

def r1365 : List ℕ := [1053, 3661, 310, 93, 163, 1550, 2033, 1387, 363, 110, 3800, 648, 3255, 2118, 156, 324, 2292, 1051, 3340, 2402, 1127, 1071, 505, 1769, 175]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1365 : PLift (checkEntries (2^34125) r1365 = true) :=
  ⟨by decide +kernel⟩

def r1366 : List ℕ := [2442, 2111, 402, 574, 2044, 424, 654, 1375, 731, 0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1366 : PLift (checkEntries (2^34150) r1366 = true) :=
  ⟨by decide +kernel⟩

open Classical
open OMA.S_oeis_a328375

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem all_count : Nat.count Has777 34160 = 30536 := by
  have hp : ∀ k, Has777 k ↔ Decimal777 (2^k) := fun _ => Iff.rfl
  have h : Nat.count Has777 0 = 0 := Nat.count_zero Has777
  have h : Nat.count Has777 25 = 1 := count_next hp r0 v0.down h
  have h : Nat.count Has777 50 = 2 := count_next hp r1 v1.down h
  have h : Nat.count Has777 75 = 2 := count_next hp r2 v2.down h
  have h : Nat.count Has777 100 = 3 := count_next hp r3 v3.down h
  have h : Nat.count Has777 125 = 3 := count_next hp r4 v4.down h
  have h : Nat.count Has777 150 = 3 := count_next hp r5 v5.down h
  have h : Nat.count Has777 175 = 5 := count_next hp r6 v6.down h
  have h : Nat.count Has777 200 = 10 := count_next hp r7 v7.down h
  have h : Nat.count Has777 225 = 11 := count_next hp r8 v8.down h
  have h : Nat.count Has777 250 = 13 := count_next hp r9 v9.down h
  have h : Nat.count Has777 275 = 14 := count_next hp r10 v10.down h
  have h : Nat.count Has777 300 = 16 := count_next hp r11 v11.down h
  have h : Nat.count Has777 325 = 20 := count_next hp r12 v12.down h
  have h : Nat.count Has777 350 = 24 := count_next hp r13 v13.down h
  have h : Nat.count Has777 375 = 27 := count_next hp r14 v14.down h
  have h : Nat.count Has777 400 = 28 := count_next hp r15 v15.down h
  have h : Nat.count Has777 425 = 30 := count_next hp r16 v16.down h
  have h : Nat.count Has777 450 = 32 := count_next hp r17 v17.down h
  have h : Nat.count Has777 475 = 36 := count_next hp r18 v18.down h
  have h : Nat.count Has777 500 = 40 := count_next hp r19 v19.down h
  have h : Nat.count Has777 525 = 44 := count_next hp r20 v20.down h
  have h : Nat.count Has777 550 = 46 := count_next hp r21 v21.down h
  have h : Nat.count Has777 575 = 48 := count_next hp r22 v22.down h
  have h : Nat.count Has777 600 = 53 := count_next hp r23 v23.down h
  have h : Nat.count Has777 625 = 58 := count_next hp r24 v24.down h
  have h : Nat.count Has777 650 = 63 := count_next hp r25 v25.down h
  have h : Nat.count Has777 675 = 70 := count_next hp r26 v26.down h
  have h : Nat.count Has777 700 = 77 := count_next hp r27 v27.down h
  have h : Nat.count Has777 725 = 86 := count_next hp r28 v28.down h
  have h : Nat.count Has777 750 = 88 := count_next hp r29 v29.down h
  have h : Nat.count Has777 775 = 92 := count_next hp r30 v30.down h
  have h : Nat.count Has777 800 = 99 := count_next hp r31 v31.down h
  have h : Nat.count Has777 825 = 105 := count_next hp r32 v32.down h
  have h : Nat.count Has777 850 = 108 := count_next hp r33 v33.down h
  have h : Nat.count Has777 875 = 111 := count_next hp r34 v34.down h
  have h : Nat.count Has777 900 = 113 := count_next hp r35 v35.down h
  have h : Nat.count Has777 925 = 117 := count_next hp r36 v36.down h
  have h : Nat.count Has777 950 = 122 := count_next hp r37 v37.down h
  have h : Nat.count Has777 975 = 129 := count_next hp r38 v38.down h
  have h : Nat.count Has777 1000 = 138 := count_next hp r39 v39.down h
  have h : Nat.count Has777 1025 = 144 := count_next hp r40 v40.down h
  have h : Nat.count Has777 1050 = 151 := count_next hp r41 v41.down h
  have h : Nat.count Has777 1075 = 154 := count_next hp r42 v42.down h
  have h : Nat.count Has777 1100 = 161 := count_next hp r43 v43.down h
  have h : Nat.count Has777 1125 = 169 := count_next hp r44 v44.down h
  have h : Nat.count Has777 1150 = 174 := count_next hp r45 v45.down h
  have h : Nat.count Has777 1175 = 180 := count_next hp r46 v46.down h
  have h : Nat.count Has777 1200 = 185 := count_next hp r47 v47.down h
  have h : Nat.count Has777 1225 = 191 := count_next hp r48 v48.down h
  have h : Nat.count Has777 1250 = 200 := count_next hp r49 v49.down h
  have h : Nat.count Has777 1275 = 206 := count_next hp r50 v50.down h
  have h : Nat.count Has777 1300 = 213 := count_next hp r51 v51.down h
  have h : Nat.count Has777 1325 = 216 := count_next hp r52 v52.down h
  have h : Nat.count Has777 1350 = 223 := count_next hp r53 v53.down h
  have h : Nat.count Has777 1375 = 232 := count_next hp r54 v54.down h
  have h : Nat.count Has777 1400 = 235 := count_next hp r55 v55.down h
  have h : Nat.count Has777 1425 = 243 := count_next hp r56 v56.down h
  have h : Nat.count Has777 1450 = 251 := count_next hp r57 v57.down h
  have h : Nat.count Has777 1475 = 259 := count_next hp r58 v58.down h
  have h : Nat.count Has777 1500 = 266 := count_next hp r59 v59.down h
  have h : Nat.count Has777 1525 = 272 := count_next hp r60 v60.down h
  have h : Nat.count Has777 1550 = 279 := count_next hp r61 v61.down h
  have h : Nat.count Has777 1575 = 288 := count_next hp r62 v62.down h
  have h : Nat.count Has777 1600 = 295 := count_next hp r63 v63.down h
  have h : Nat.count Has777 1625 = 307 := count_next hp r64 v64.down h
  have h : Nat.count Has777 1650 = 319 := count_next hp r65 v65.down h
  have h : Nat.count Has777 1675 = 327 := count_next hp r66 v66.down h
  have h : Nat.count Has777 1700 = 339 := count_next hp r67 v67.down h
  have h : Nat.count Has777 1725 = 348 := count_next hp r68 v68.down h
  have h : Nat.count Has777 1750 = 354 := count_next hp r69 v69.down h
  have h : Nat.count Has777 1775 = 365 := count_next hp r70 v70.down h
  have h : Nat.count Has777 1800 = 373 := count_next hp r71 v71.down h
  have h : Nat.count Has777 1825 = 382 := count_next hp r72 v72.down h
  have h : Nat.count Has777 1850 = 394 := count_next hp r73 v73.down h
  have h : Nat.count Has777 1875 = 404 := count_next hp r74 v74.down h
  have h : Nat.count Has777 1900 = 409 := count_next hp r75 v75.down h
  have h : Nat.count Has777 1925 = 419 := count_next hp r76 v76.down h
  have h : Nat.count Has777 1950 = 425 := count_next hp r77 v77.down h
  have h : Nat.count Has777 1975 = 435 := count_next hp r78 v78.down h
  have h : Nat.count Has777 2000 = 447 := count_next hp r79 v79.down h
  have h : Nat.count Has777 2025 = 456 := count_next hp r80 v80.down h
  have h : Nat.count Has777 2050 = 470 := count_next hp r81 v81.down h
  have h : Nat.count Has777 2075 = 481 := count_next hp r82 v82.down h
  have h : Nat.count Has777 2100 = 492 := count_next hp r83 v83.down h
  have h : Nat.count Has777 2125 = 505 := count_next hp r84 v84.down h
  have h : Nat.count Has777 2150 = 516 := count_next hp r85 v85.down h
  have h : Nat.count Has777 2175 = 527 := count_next hp r86 v86.down h
  have h : Nat.count Has777 2200 = 537 := count_next hp r87 v87.down h
  have h : Nat.count Has777 2225 = 550 := count_next hp r88 v88.down h
  have h : Nat.count Has777 2250 = 560 := count_next hp r89 v89.down h
  have h : Nat.count Has777 2275 = 572 := count_next hp r90 v90.down h
  have h : Nat.count Has777 2300 = 584 := count_next hp r91 v91.down h
  have h : Nat.count Has777 2325 = 597 := count_next hp r92 v92.down h
  have h : Nat.count Has777 2350 = 610 := count_next hp r93 v93.down h
  have h : Nat.count Has777 2375 = 623 := count_next hp r94 v94.down h
  have h : Nat.count Has777 2400 = 638 := count_next hp r95 v95.down h
  have h : Nat.count Has777 2425 = 653 := count_next hp r96 v96.down h
  have h : Nat.count Has777 2450 = 666 := count_next hp r97 v97.down h
  have h : Nat.count Has777 2475 = 679 := count_next hp r98 v98.down h
  have h : Nat.count Has777 2500 = 692 := count_next hp r99 v99.down h
  have h : Nat.count Has777 2525 = 705 := count_next hp r100 v100.down h
  have h : Nat.count Has777 2550 = 717 := count_next hp r101 v101.down h
  have h : Nat.count Has777 2575 = 730 := count_next hp r102 v102.down h
  have h : Nat.count Has777 2600 = 744 := count_next hp r103 v103.down h
  have h : Nat.count Has777 2625 = 760 := count_next hp r104 v104.down h
  have h : Nat.count Has777 2650 = 775 := count_next hp r105 v105.down h
  have h : Nat.count Has777 2675 = 789 := count_next hp r106 v106.down h
  have h : Nat.count Has777 2700 = 798 := count_next hp r107 v107.down h
  have h : Nat.count Has777 2725 = 814 := count_next hp r108 v108.down h
  have h : Nat.count Has777 2750 = 825 := count_next hp r109 v109.down h
  have h : Nat.count Has777 2775 = 837 := count_next hp r110 v110.down h
  have h : Nat.count Has777 2800 = 850 := count_next hp r111 v111.down h
  have h : Nat.count Has777 2825 = 869 := count_next hp r112 v112.down h
  have h : Nat.count Has777 2850 = 882 := count_next hp r113 v113.down h
  have h : Nat.count Has777 2875 = 892 := count_next hp r114 v114.down h
  have h : Nat.count Has777 2900 = 908 := count_next hp r115 v115.down h
  have h : Nat.count Has777 2925 = 921 := count_next hp r116 v116.down h
  have h : Nat.count Has777 2950 = 940 := count_next hp r117 v117.down h
  have h : Nat.count Has777 2975 = 956 := count_next hp r118 v118.down h
  have h : Nat.count Has777 3000 = 969 := count_next hp r119 v119.down h
  have h : Nat.count Has777 3025 = 979 := count_next hp r120 v120.down h
  have h : Nat.count Has777 3050 = 995 := count_next hp r121 v121.down h
  have h : Nat.count Has777 3075 = 1008 := count_next hp r122 v122.down h
  have h : Nat.count Has777 3100 = 1026 := count_next hp r123 v123.down h
  have h : Nat.count Has777 3125 = 1037 := count_next hp r124 v124.down h
  have h : Nat.count Has777 3150 = 1049 := count_next hp r125 v125.down h
  have h : Nat.count Has777 3175 = 1063 := count_next hp r126 v126.down h
  have h : Nat.count Has777 3200 = 1074 := count_next hp r127 v127.down h
  have h : Nat.count Has777 3225 = 1088 := count_next hp r128 v128.down h
  have h : Nat.count Has777 3250 = 1107 := count_next hp r129 v129.down h
  have h : Nat.count Has777 3275 = 1122 := count_next hp r130 v130.down h
  have h : Nat.count Has777 3300 = 1137 := count_next hp r131 v131.down h
  have h : Nat.count Has777 3325 = 1154 := count_next hp r132 v132.down h
  have h : Nat.count Has777 3350 = 1169 := count_next hp r133 v133.down h
  have h : Nat.count Has777 3375 = 1187 := count_next hp r134 v134.down h
  have h : Nat.count Has777 3400 = 1201 := count_next hp r135 v135.down h
  have h : Nat.count Has777 3425 = 1218 := count_next hp r136 v136.down h
  have h : Nat.count Has777 3450 = 1234 := count_next hp r137 v137.down h
  have h : Nat.count Has777 3475 = 1247 := count_next hp r138 v138.down h
  have h : Nat.count Has777 3500 = 1261 := count_next hp r139 v139.down h
  have h : Nat.count Has777 3525 = 1278 := count_next hp r140 v140.down h
  have h : Nat.count Has777 3550 = 1288 := count_next hp r141 v141.down h
  have h : Nat.count Has777 3575 = 1300 := count_next hp r142 v142.down h
  have h : Nat.count Has777 3600 = 1319 := count_next hp r143 v143.down h
  have h : Nat.count Has777 3625 = 1334 := count_next hp r144 v144.down h
  have h : Nat.count Has777 3650 = 1349 := count_next hp r145 v145.down h
  have h : Nat.count Has777 3675 = 1362 := count_next hp r146 v146.down h
  have h : Nat.count Has777 3700 = 1382 := count_next hp r147 v147.down h
  have h : Nat.count Has777 3725 = 1401 := count_next hp r148 v148.down h
  have h : Nat.count Has777 3750 = 1420 := count_next hp r149 v149.down h
  have h : Nat.count Has777 3775 = 1439 := count_next hp r150 v150.down h
  have h : Nat.count Has777 3800 = 1454 := count_next hp r151 v151.down h
  have h : Nat.count Has777 3825 = 1470 := count_next hp r152 v152.down h
  have h : Nat.count Has777 3850 = 1484 := count_next hp r153 v153.down h
  have h : Nat.count Has777 3875 = 1503 := count_next hp r154 v154.down h
  have h : Nat.count Has777 3900 = 1522 := count_next hp r155 v155.down h
  have h : Nat.count Has777 3925 = 1537 := count_next hp r156 v156.down h
  have h : Nat.count Has777 3950 = 1557 := count_next hp r157 v157.down h
  have h : Nat.count Has777 3975 = 1574 := count_next hp r158 v158.down h
  have h : Nat.count Has777 4000 = 1590 := count_next hp r159 v159.down h
  have h : Nat.count Has777 4025 = 1612 := count_next hp r160 v160.down h
  have h : Nat.count Has777 4050 = 1631 := count_next hp r161 v161.down h
  have h : Nat.count Has777 4075 = 1646 := count_next hp r162 v162.down h
  have h : Nat.count Has777 4100 = 1666 := count_next hp r163 v163.down h
  have h : Nat.count Has777 4125 = 1681 := count_next hp r164 v164.down h
  have h : Nat.count Has777 4150 = 1692 := count_next hp r165 v165.down h
  have h : Nat.count Has777 4175 = 1707 := count_next hp r166 v166.down h
  have h : Nat.count Has777 4200 = 1725 := count_next hp r167 v167.down h
  have h : Nat.count Has777 4225 = 1740 := count_next hp r168 v168.down h
  have h : Nat.count Has777 4250 = 1757 := count_next hp r169 v169.down h
  have h : Nat.count Has777 4275 = 1774 := count_next hp r170 v170.down h
  have h : Nat.count Has777 4300 = 1787 := count_next hp r171 v171.down h
  have h : Nat.count Has777 4325 = 1805 := count_next hp r172 v172.down h
  have h : Nat.count Has777 4350 = 1822 := count_next hp r173 v173.down h
  have h : Nat.count Has777 4375 = 1837 := count_next hp r174 v174.down h
  have h : Nat.count Has777 4400 = 1856 := count_next hp r175 v175.down h
  have h : Nat.count Has777 4425 = 1872 := count_next hp r176 v176.down h
  have h : Nat.count Has777 4450 = 1893 := count_next hp r177 v177.down h
  have h : Nat.count Has777 4475 = 1908 := count_next hp r178 v178.down h
  have h : Nat.count Has777 4500 = 1928 := count_next hp r179 v179.down h
  have h : Nat.count Has777 4525 = 1945 := count_next hp r180 v180.down h
  have h : Nat.count Has777 4550 = 1958 := count_next hp r181 v181.down h
  have h : Nat.count Has777 4575 = 1977 := count_next hp r182 v182.down h
  have h : Nat.count Has777 4600 = 1995 := count_next hp r183 v183.down h
  have h : Nat.count Has777 4625 = 2013 := count_next hp r184 v184.down h
  have h : Nat.count Has777 4650 = 2033 := count_next hp r185 v185.down h
  have h : Nat.count Has777 4675 = 2050 := count_next hp r186 v186.down h
  have h : Nat.count Has777 4700 = 2069 := count_next hp r187 v187.down h
  have h : Nat.count Has777 4725 = 2087 := count_next hp r188 v188.down h
  have h : Nat.count Has777 4750 = 2107 := count_next hp r189 v189.down h
  have h : Nat.count Has777 4775 = 2128 := count_next hp r190 v190.down h
  have h : Nat.count Has777 4800 = 2147 := count_next hp r191 v191.down h
  have h : Nat.count Has777 4825 = 2168 := count_next hp r192 v192.down h
  have h : Nat.count Has777 4850 = 2188 := count_next hp r193 v193.down h
  have h : Nat.count Has777 4875 = 2206 := count_next hp r194 v194.down h
  have h : Nat.count Has777 4900 = 2225 := count_next hp r195 v195.down h
  have h : Nat.count Has777 4925 = 2250 := count_next hp r196 v196.down h
  have h : Nat.count Has777 4950 = 2268 := count_next hp r197 v197.down h
  have h : Nat.count Has777 4975 = 2286 := count_next hp r198 v198.down h
  have h : Nat.count Has777 5000 = 2304 := count_next hp r199 v199.down h
  have h : Nat.count Has777 5025 = 2323 := count_next hp r200 v200.down h
  have h : Nat.count Has777 5050 = 2340 := count_next hp r201 v201.down h
  have h : Nat.count Has777 5075 = 2356 := count_next hp r202 v202.down h
  have h : Nat.count Has777 5100 = 2372 := count_next hp r203 v203.down h
  have h : Nat.count Has777 5125 = 2392 := count_next hp r204 v204.down h
  have h : Nat.count Has777 5150 = 2411 := count_next hp r205 v205.down h
  have h : Nat.count Has777 5175 = 2432 := count_next hp r206 v206.down h
  have h : Nat.count Has777 5200 = 2449 := count_next hp r207 v207.down h
  have h : Nat.count Has777 5225 = 2472 := count_next hp r208 v208.down h
  have h : Nat.count Has777 5250 = 2488 := count_next hp r209 v209.down h
  have h : Nat.count Has777 5275 = 2511 := count_next hp r210 v210.down h
  have h : Nat.count Has777 5300 = 2529 := count_next hp r211 v211.down h
  have h : Nat.count Has777 5325 = 2548 := count_next hp r212 v212.down h
  have h : Nat.count Has777 5350 = 2568 := count_next hp r213 v213.down h
  have h : Nat.count Has777 5375 = 2586 := count_next hp r214 v214.down h
  have h : Nat.count Has777 5400 = 2607 := count_next hp r215 v215.down h
  have h : Nat.count Has777 5425 = 2628 := count_next hp r216 v216.down h
  have h : Nat.count Has777 5450 = 2646 := count_next hp r217 v217.down h
  have h : Nat.count Has777 5475 = 2666 := count_next hp r218 v218.down h
  have h : Nat.count Has777 5500 = 2686 := count_next hp r219 v219.down h
  have h : Nat.count Has777 5525 = 2705 := count_next hp r220 v220.down h
  have h : Nat.count Has777 5550 = 2724 := count_next hp r221 v221.down h
  have h : Nat.count Has777 5575 = 2744 := count_next hp r222 v222.down h
  have h : Nat.count Has777 5600 = 2761 := count_next hp r223 v223.down h
  have h : Nat.count Has777 5625 = 2781 := count_next hp r224 v224.down h
  have h : Nat.count Has777 5650 = 2799 := count_next hp r225 v225.down h
  have h : Nat.count Has777 5675 = 2816 := count_next hp r226 v226.down h
  have h : Nat.count Has777 5700 = 2836 := count_next hp r227 v227.down h
  have h : Nat.count Has777 5725 = 2855 := count_next hp r228 v228.down h
  have h : Nat.count Has777 5750 = 2874 := count_next hp r229 v229.down h
  have h : Nat.count Has777 5775 = 2893 := count_next hp r230 v230.down h
  have h : Nat.count Has777 5800 = 2914 := count_next hp r231 v231.down h
  have h : Nat.count Has777 5825 = 2930 := count_next hp r232 v232.down h
  have h : Nat.count Has777 5850 = 2951 := count_next hp r233 v233.down h
  have h : Nat.count Has777 5875 = 2969 := count_next hp r234 v234.down h
  have h : Nat.count Has777 5900 = 2989 := count_next hp r235 v235.down h
  have h : Nat.count Has777 5925 = 3009 := count_next hp r236 v236.down h
  have h : Nat.count Has777 5950 = 3029 := count_next hp r237 v237.down h
  have h : Nat.count Has777 5975 = 3051 := count_next hp r238 v238.down h
  have h : Nat.count Has777 6000 = 3067 := count_next hp r239 v239.down h
  have h : Nat.count Has777 6025 = 3083 := count_next hp r240 v240.down h
  have h : Nat.count Has777 6050 = 3103 := count_next hp r241 v241.down h
  have h : Nat.count Has777 6075 = 3124 := count_next hp r242 v242.down h
  have h : Nat.count Has777 6100 = 3142 := count_next hp r243 v243.down h
  have h : Nat.count Has777 6125 = 3163 := count_next hp r244 v244.down h
  have h : Nat.count Has777 6150 = 3184 := count_next hp r245 v245.down h
  have h : Nat.count Has777 6175 = 3207 := count_next hp r246 v246.down h
  have h : Nat.count Has777 6200 = 3227 := count_next hp r247 v247.down h
  have h : Nat.count Has777 6225 = 3243 := count_next hp r248 v248.down h
  have h : Nat.count Has777 6250 = 3263 := count_next hp r249 v249.down h
  have h : Nat.count Has777 6275 = 3286 := count_next hp r250 v250.down h
  have h : Nat.count Has777 6300 = 3307 := count_next hp r251 v251.down h
  have h : Nat.count Has777 6325 = 3331 := count_next hp r252 v252.down h
  have h : Nat.count Has777 6350 = 3348 := count_next hp r253 v253.down h
  have h : Nat.count Has777 6375 = 3367 := count_next hp r254 v254.down h
  have h : Nat.count Has777 6400 = 3389 := count_next hp r255 v255.down h
  have h : Nat.count Has777 6425 = 3411 := count_next hp r256 v256.down h
  have h : Nat.count Has777 6450 = 3434 := count_next hp r257 v257.down h
  have h : Nat.count Has777 6475 = 3455 := count_next hp r258 v258.down h
  have h : Nat.count Has777 6500 = 3474 := count_next hp r259 v259.down h
  have h : Nat.count Has777 6525 = 3494 := count_next hp r260 v260.down h
  have h : Nat.count Has777 6550 = 3516 := count_next hp r261 v261.down h
  have h : Nat.count Has777 6575 = 3537 := count_next hp r262 v262.down h
  have h : Nat.count Has777 6600 = 3559 := count_next hp r263 v263.down h
  have h : Nat.count Has777 6625 = 3576 := count_next hp r264 v264.down h
  have h : Nat.count Has777 6650 = 3597 := count_next hp r265 v265.down h
  have h : Nat.count Has777 6675 = 3618 := count_next hp r266 v266.down h
  have h : Nat.count Has777 6700 = 3641 := count_next hp r267 v267.down h
  have h : Nat.count Has777 6725 = 3662 := count_next hp r268 v268.down h
  have h : Nat.count Has777 6750 = 3682 := count_next hp r269 v269.down h
  have h : Nat.count Has777 6775 = 3704 := count_next hp r270 v270.down h
  have h : Nat.count Has777 6800 = 3722 := count_next hp r271 v271.down h
  have h : Nat.count Has777 6825 = 3745 := count_next hp r272 v272.down h
  have h : Nat.count Has777 6850 = 3769 := count_next hp r273 v273.down h
  have h : Nat.count Has777 6875 = 3785 := count_next hp r274 v274.down h
  have h : Nat.count Has777 6900 = 3809 := count_next hp r275 v275.down h
  have h : Nat.count Has777 6925 = 3830 := count_next hp r276 v276.down h
  have h : Nat.count Has777 6950 = 3853 := count_next hp r277 v277.down h
  have h : Nat.count Has777 6975 = 3874 := count_next hp r278 v278.down h
  have h : Nat.count Has777 7000 = 3897 := count_next hp r279 v279.down h
  have h : Nat.count Has777 7025 = 3918 := count_next hp r280 v280.down h
  have h : Nat.count Has777 7050 = 3936 := count_next hp r281 v281.down h
  have h : Nat.count Has777 7075 = 3955 := count_next hp r282 v282.down h
  have h : Nat.count Has777 7100 = 3977 := count_next hp r283 v283.down h
  have h : Nat.count Has777 7125 = 4000 := count_next hp r284 v284.down h
  have h : Nat.count Has777 7150 = 4021 := count_next hp r285 v285.down h
  have h : Nat.count Has777 7175 = 4045 := count_next hp r286 v286.down h
  have h : Nat.count Has777 7200 = 4066 := count_next hp r287 v287.down h
  have h : Nat.count Has777 7225 = 4086 := count_next hp r288 v288.down h
  have h : Nat.count Has777 7250 = 4105 := count_next hp r289 v289.down h
  have h : Nat.count Has777 7275 = 4123 := count_next hp r290 v290.down h
  have h : Nat.count Has777 7300 = 4145 := count_next hp r291 v291.down h
  have h : Nat.count Has777 7325 = 4169 := count_next hp r292 v292.down h
  have h : Nat.count Has777 7350 = 4191 := count_next hp r293 v293.down h
  have h : Nat.count Has777 7375 = 4212 := count_next hp r294 v294.down h
  have h : Nat.count Has777 7400 = 4234 := count_next hp r295 v295.down h
  have h : Nat.count Has777 7425 = 4258 := count_next hp r296 v296.down h
  have h : Nat.count Has777 7450 = 4279 := count_next hp r297 v297.down h
  have h : Nat.count Has777 7475 = 4302 := count_next hp r298 v298.down h
  have h : Nat.count Has777 7500 = 4323 := count_next hp r299 v299.down h
  have h : Nat.count Has777 7525 = 4346 := count_next hp r300 v300.down h
  have h : Nat.count Has777 7550 = 4369 := count_next hp r301 v301.down h
  have h : Nat.count Has777 7575 = 4390 := count_next hp r302 v302.down h
  have h : Nat.count Has777 7600 = 4413 := count_next hp r303 v303.down h
  have h : Nat.count Has777 7625 = 4435 := count_next hp r304 v304.down h
  have h : Nat.count Has777 7650 = 4458 := count_next hp r305 v305.down h
  have h : Nat.count Has777 7675 = 4480 := count_next hp r306 v306.down h
  have h : Nat.count Has777 7700 = 4500 := count_next hp r307 v307.down h
  have h : Nat.count Has777 7725 = 4524 := count_next hp r308 v308.down h
  have h : Nat.count Has777 7750 = 4542 := count_next hp r309 v309.down h
  have h : Nat.count Has777 7775 = 4566 := count_next hp r310 v310.down h
  have h : Nat.count Has777 7800 = 4588 := count_next hp r311 v311.down h
  have h : Nat.count Has777 7825 = 4609 := count_next hp r312 v312.down h
  have h : Nat.count Has777 7850 = 4633 := count_next hp r313 v313.down h
  have h : Nat.count Has777 7875 = 4656 := count_next hp r314 v314.down h
  have h : Nat.count Has777 7900 = 4677 := count_next hp r315 v315.down h
  have h : Nat.count Has777 7925 = 4699 := count_next hp r316 v316.down h
  have h : Nat.count Has777 7950 = 4721 := count_next hp r317 v317.down h
  have h : Nat.count Has777 7975 = 4743 := count_next hp r318 v318.down h
  have h : Nat.count Has777 8000 = 4763 := count_next hp r319 v319.down h
  have h : Nat.count Has777 8025 = 4786 := count_next hp r320 v320.down h
  have h : Nat.count Has777 8050 = 4810 := count_next hp r321 v321.down h
  have h : Nat.count Has777 8075 = 4832 := count_next hp r322 v322.down h
  have h : Nat.count Has777 8100 = 4855 := count_next hp r323 v323.down h
  have h : Nat.count Has777 8125 = 4879 := count_next hp r324 v324.down h
  have h : Nat.count Has777 8150 = 4902 := count_next hp r325 v325.down h
  have h : Nat.count Has777 8175 = 4925 := count_next hp r326 v326.down h
  have h : Nat.count Has777 8200 = 4949 := count_next hp r327 v327.down h
  have h : Nat.count Has777 8225 = 4971 := count_next hp r328 v328.down h
  have h : Nat.count Has777 8250 = 4994 := count_next hp r329 v329.down h
  have h : Nat.count Has777 8275 = 5016 := count_next hp r330 v330.down h
  have h : Nat.count Has777 8300 = 5039 := count_next hp r331 v331.down h
  have h : Nat.count Has777 8325 = 5062 := count_next hp r332 v332.down h
  have h : Nat.count Has777 8350 = 5083 := count_next hp r333 v333.down h
  have h : Nat.count Has777 8375 = 5104 := count_next hp r334 v334.down h
  have h : Nat.count Has777 8400 = 5126 := count_next hp r335 v335.down h
  have h : Nat.count Has777 8425 = 5145 := count_next hp r336 v336.down h
  have h : Nat.count Has777 8450 = 5166 := count_next hp r337 v337.down h
  have h : Nat.count Has777 8475 = 5190 := count_next hp r338 v338.down h
  have h : Nat.count Has777 8500 = 5213 := count_next hp r339 v339.down h
  have h : Nat.count Has777 8525 = 5236 := count_next hp r340 v340.down h
  have h : Nat.count Has777 8550 = 5260 := count_next hp r341 v341.down h
  have h : Nat.count Has777 8575 = 5279 := count_next hp r342 v342.down h
  have h : Nat.count Has777 8600 = 5304 := count_next hp r343 v343.down h
  have h : Nat.count Has777 8625 = 5326 := count_next hp r344 v344.down h
  have h : Nat.count Has777 8650 = 5346 := count_next hp r345 v345.down h
  have h : Nat.count Has777 8675 = 5368 := count_next hp r346 v346.down h
  have h : Nat.count Has777 8700 = 5391 := count_next hp r347 v347.down h
  have h : Nat.count Has777 8725 = 5416 := count_next hp r348 v348.down h
  have h : Nat.count Has777 8750 = 5440 := count_next hp r349 v349.down h
  have h : Nat.count Has777 8775 = 5463 := count_next hp r350 v350.down h
  have h : Nat.count Has777 8800 = 5486 := count_next hp r351 v351.down h
  have h : Nat.count Has777 8825 = 5508 := count_next hp r352 v352.down h
  have h : Nat.count Has777 8850 = 5532 := count_next hp r353 v353.down h
  have h : Nat.count Has777 8875 = 5553 := count_next hp r354 v354.down h
  have h : Nat.count Has777 8900 = 5576 := count_next hp r355 v355.down h
  have h : Nat.count Has777 8925 = 5600 := count_next hp r356 v356.down h
  have h : Nat.count Has777 8950 = 5624 := count_next hp r357 v357.down h
  have h : Nat.count Has777 8975 = 5646 := count_next hp r358 v358.down h
  have h : Nat.count Has777 9000 = 5667 := count_next hp r359 v359.down h
  have h : Nat.count Has777 9025 = 5691 := count_next hp r360 v360.down h
  have h : Nat.count Has777 9050 = 5716 := count_next hp r361 v361.down h
  have h : Nat.count Has777 9075 = 5741 := count_next hp r362 v362.down h
  have h : Nat.count Has777 9100 = 5762 := count_next hp r363 v363.down h
  have h : Nat.count Has777 9125 = 5787 := count_next hp r364 v364.down h
  have h : Nat.count Has777 9150 = 5810 := count_next hp r365 v365.down h
  have h : Nat.count Has777 9175 = 5834 := count_next hp r366 v366.down h
  have h : Nat.count Has777 9200 = 5858 := count_next hp r367 v367.down h
  have h : Nat.count Has777 9225 = 5878 := count_next hp r368 v368.down h
  have h : Nat.count Has777 9250 = 5900 := count_next hp r369 v369.down h
  have h : Nat.count Has777 9275 = 5925 := count_next hp r370 v370.down h
  have h : Nat.count Has777 9300 = 5948 := count_next hp r371 v371.down h
  have h : Nat.count Has777 9325 = 5972 := count_next hp r372 v372.down h
  have h : Nat.count Has777 9350 = 5997 := count_next hp r373 v373.down h
  have h : Nat.count Has777 9375 = 6020 := count_next hp r374 v374.down h
  have h : Nat.count Has777 9400 = 6041 := count_next hp r375 v375.down h
  have h : Nat.count Has777 9425 = 6064 := count_next hp r376 v376.down h
  have h : Nat.count Has777 9450 = 6089 := count_next hp r377 v377.down h
  have h : Nat.count Has777 9475 = 6108 := count_next hp r378 v378.down h
  have h : Nat.count Has777 9500 = 6132 := count_next hp r379 v379.down h
  have h : Nat.count Has777 9525 = 6155 := count_next hp r380 v380.down h
  have h : Nat.count Has777 9550 = 6179 := count_next hp r381 v381.down h
  have h : Nat.count Has777 9575 = 6202 := count_next hp r382 v382.down h
  have h : Nat.count Has777 9600 = 6225 := count_next hp r383 v383.down h
  have h : Nat.count Has777 9625 = 6248 := count_next hp r384 v384.down h
  have h : Nat.count Has777 9650 = 6272 := count_next hp r385 v385.down h
  have h : Nat.count Has777 9675 = 6297 := count_next hp r386 v386.down h
  have h : Nat.count Has777 9700 = 6322 := count_next hp r387 v387.down h
  have h : Nat.count Has777 9725 = 6346 := count_next hp r388 v388.down h
  have h : Nat.count Has777 9750 = 6368 := count_next hp r389 v389.down h
  have h : Nat.count Has777 9775 = 6390 := count_next hp r390 v390.down h
  have h : Nat.count Has777 9800 = 6412 := count_next hp r391 v391.down h
  have h : Nat.count Has777 9825 = 6437 := count_next hp r392 v392.down h
  have h : Nat.count Has777 9850 = 6461 := count_next hp r393 v393.down h
  have h : Nat.count Has777 9875 = 6485 := count_next hp r394 v394.down h
  have h : Nat.count Has777 9900 = 6509 := count_next hp r395 v395.down h
  have h : Nat.count Has777 9925 = 6533 := count_next hp r396 v396.down h
  have h : Nat.count Has777 9950 = 6556 := count_next hp r397 v397.down h
  have h : Nat.count Has777 9975 = 6579 := count_next hp r398 v398.down h
  have h : Nat.count Has777 10000 = 6603 := count_next hp r399 v399.down h
  have h : Nat.count Has777 10025 = 6627 := count_next hp r400 v400.down h
  have h : Nat.count Has777 10050 = 6648 := count_next hp r401 v401.down h
  have h : Nat.count Has777 10075 = 6672 := count_next hp r402 v402.down h
  have h : Nat.count Has777 10100 = 6696 := count_next hp r403 v403.down h
  have h : Nat.count Has777 10125 = 6720 := count_next hp r404 v404.down h
  have h : Nat.count Has777 10150 = 6744 := count_next hp r405 v405.down h
  have h : Nat.count Has777 10175 = 6769 := count_next hp r406 v406.down h
  have h : Nat.count Has777 10200 = 6792 := count_next hp r407 v407.down h
  have h : Nat.count Has777 10225 = 6815 := count_next hp r408 v408.down h
  have h : Nat.count Has777 10250 = 6838 := count_next hp r409 v409.down h
  have h : Nat.count Has777 10275 = 6863 := count_next hp r410 v410.down h
  have h : Nat.count Has777 10300 = 6887 := count_next hp r411 v411.down h
  have h : Nat.count Has777 10325 = 6911 := count_next hp r412 v412.down h
  have h : Nat.count Has777 10350 = 6935 := count_next hp r413 v413.down h
  have h : Nat.count Has777 10375 = 6960 := count_next hp r414 v414.down h
  have h : Nat.count Has777 10400 = 6982 := count_next hp r415 v415.down h
  have h : Nat.count Has777 10425 = 7007 := count_next hp r416 v416.down h
  have h : Nat.count Has777 10450 = 7029 := count_next hp r417 v417.down h
  have h : Nat.count Has777 10475 = 7052 := count_next hp r418 v418.down h
  have h : Nat.count Has777 10500 = 7076 := count_next hp r419 v419.down h
  have h : Nat.count Has777 10525 = 7101 := count_next hp r420 v420.down h
  have h : Nat.count Has777 10550 = 7124 := count_next hp r421 v421.down h
  have h : Nat.count Has777 10575 = 7146 := count_next hp r422 v422.down h
  have h : Nat.count Has777 10600 = 7170 := count_next hp r423 v423.down h
  have h : Nat.count Has777 10625 = 7194 := count_next hp r424 v424.down h
  have h : Nat.count Has777 10650 = 7219 := count_next hp r425 v425.down h
  have h : Nat.count Has777 10675 = 7242 := count_next hp r426 v426.down h
  have h : Nat.count Has777 10700 = 7265 := count_next hp r427 v427.down h
  have h : Nat.count Has777 10725 = 7290 := count_next hp r428 v428.down h
  have h : Nat.count Has777 10750 = 7315 := count_next hp r429 v429.down h
  have h : Nat.count Has777 10775 = 7339 := count_next hp r430 v430.down h
  have h : Nat.count Has777 10800 = 7363 := count_next hp r431 v431.down h
  have h : Nat.count Has777 10825 = 7387 := count_next hp r432 v432.down h
  have h : Nat.count Has777 10850 = 7410 := count_next hp r433 v433.down h
  have h : Nat.count Has777 10875 = 7434 := count_next hp r434 v434.down h
  have h : Nat.count Has777 10900 = 7456 := count_next hp r435 v435.down h
  have h : Nat.count Has777 10925 = 7479 := count_next hp r436 v436.down h
  have h : Nat.count Has777 10950 = 7504 := count_next hp r437 v437.down h
  have h : Nat.count Has777 10975 = 7527 := count_next hp r438 v438.down h
  have h : Nat.count Has777 11000 = 7549 := count_next hp r439 v439.down h
  have h : Nat.count Has777 11025 = 7572 := count_next hp r440 v440.down h
  have h : Nat.count Has777 11050 = 7596 := count_next hp r441 v441.down h
  have h : Nat.count Has777 11075 = 7620 := count_next hp r442 v442.down h
  have h : Nat.count Has777 11100 = 7645 := count_next hp r443 v443.down h
  have h : Nat.count Has777 11125 = 7669 := count_next hp r444 v444.down h
  have h : Nat.count Has777 11150 = 7694 := count_next hp r445 v445.down h
  have h : Nat.count Has777 11175 = 7719 := count_next hp r446 v446.down h
  have h : Nat.count Has777 11200 = 7743 := count_next hp r447 v447.down h
  have h : Nat.count Has777 11225 = 7768 := count_next hp r448 v448.down h
  have h : Nat.count Has777 11250 = 7792 := count_next hp r449 v449.down h
  have h : Nat.count Has777 11275 = 7816 := count_next hp r450 v450.down h
  have h : Nat.count Has777 11300 = 7840 := count_next hp r451 v451.down h
  have h : Nat.count Has777 11325 = 7863 := count_next hp r452 v452.down h
  have h : Nat.count Has777 11350 = 7887 := count_next hp r453 v453.down h
  have h : Nat.count Has777 11375 = 7910 := count_next hp r454 v454.down h
  have h : Nat.count Has777 11400 = 7934 := count_next hp r455 v455.down h
  have h : Nat.count Has777 11425 = 7958 := count_next hp r456 v456.down h
  have h : Nat.count Has777 11450 = 7983 := count_next hp r457 v457.down h
  have h : Nat.count Has777 11475 = 8008 := count_next hp r458 v458.down h
  have h : Nat.count Has777 11500 = 8033 := count_next hp r459 v459.down h
  have h : Nat.count Has777 11525 = 8058 := count_next hp r460 v460.down h
  have h : Nat.count Has777 11550 = 8082 := count_next hp r461 v461.down h
  have h : Nat.count Has777 11575 = 8107 := count_next hp r462 v462.down h
  have h : Nat.count Has777 11600 = 8132 := count_next hp r463 v463.down h
  have h : Nat.count Has777 11625 = 8157 := count_next hp r464 v464.down h
  have h : Nat.count Has777 11650 = 8182 := count_next hp r465 v465.down h
  have h : Nat.count Has777 11675 = 8207 := count_next hp r466 v466.down h
  have h : Nat.count Has777 11700 = 8229 := count_next hp r467 v467.down h
  have h : Nat.count Has777 11725 = 8253 := count_next hp r468 v468.down h
  have h : Nat.count Has777 11750 = 8277 := count_next hp r469 v469.down h
  have h : Nat.count Has777 11775 = 8302 := count_next hp r470 v470.down h
  have h : Nat.count Has777 11800 = 8326 := count_next hp r471 v471.down h
  have h : Nat.count Has777 11825 = 8351 := count_next hp r472 v472.down h
  have h : Nat.count Has777 11850 = 8375 := count_next hp r473 v473.down h
  have h : Nat.count Has777 11875 = 8400 := count_next hp r474 v474.down h
  have h : Nat.count Has777 11900 = 8424 := count_next hp r475 v475.down h
  have h : Nat.count Has777 11925 = 8448 := count_next hp r476 v476.down h
  have h : Nat.count Has777 11950 = 8472 := count_next hp r477 v477.down h
  have h : Nat.count Has777 11975 = 8497 := count_next hp r478 v478.down h
  have h : Nat.count Has777 12000 = 8521 := count_next hp r479 v479.down h
  have h : Nat.count Has777 12025 = 8544 := count_next hp r480 v480.down h
  have h : Nat.count Has777 12050 = 8569 := count_next hp r481 v481.down h
  have h : Nat.count Has777 12075 = 8594 := count_next hp r482 v482.down h
  have h : Nat.count Has777 12100 = 8614 := count_next hp r483 v483.down h
  have h : Nat.count Has777 12125 = 8639 := count_next hp r484 v484.down h
  have h : Nat.count Has777 12150 = 8664 := count_next hp r485 v485.down h
  have h : Nat.count Has777 12175 = 8689 := count_next hp r486 v486.down h
  have h : Nat.count Has777 12200 = 8712 := count_next hp r487 v487.down h
  have h : Nat.count Has777 12225 = 8737 := count_next hp r488 v488.down h
  have h : Nat.count Has777 12250 = 8761 := count_next hp r489 v489.down h
  have h : Nat.count Has777 12275 = 8786 := count_next hp r490 v490.down h
  have h : Nat.count Has777 12300 = 8811 := count_next hp r491 v491.down h
  have h : Nat.count Has777 12325 = 8836 := count_next hp r492 v492.down h
  have h : Nat.count Has777 12350 = 8858 := count_next hp r493 v493.down h
  have h : Nat.count Has777 12375 = 8881 := count_next hp r494 v494.down h
  have h : Nat.count Has777 12400 = 8905 := count_next hp r495 v495.down h
  have h : Nat.count Has777 12425 = 8927 := count_next hp r496 v496.down h
  have h : Nat.count Has777 12450 = 8952 := count_next hp r497 v497.down h
  have h : Nat.count Has777 12475 = 8976 := count_next hp r498 v498.down h
  have h : Nat.count Has777 12500 = 9000 := count_next hp r499 v499.down h
  have h : Nat.count Has777 12525 = 9025 := count_next hp r500 v500.down h
  have h : Nat.count Has777 12550 = 9049 := count_next hp r501 v501.down h
  have h : Nat.count Has777 12575 = 9074 := count_next hp r502 v502.down h
  have h : Nat.count Has777 12600 = 9099 := count_next hp r503 v503.down h
  have h : Nat.count Has777 12625 = 9121 := count_next hp r504 v504.down h
  have h : Nat.count Has777 12650 = 9145 := count_next hp r505 v505.down h
  have h : Nat.count Has777 12675 = 9169 := count_next hp r506 v506.down h
  have h : Nat.count Has777 12700 = 9193 := count_next hp r507 v507.down h
  have h : Nat.count Has777 12725 = 9217 := count_next hp r508 v508.down h
  have h : Nat.count Has777 12750 = 9242 := count_next hp r509 v509.down h
  have h : Nat.count Has777 12775 = 9266 := count_next hp r510 v510.down h
  have h : Nat.count Has777 12800 = 9291 := count_next hp r511 v511.down h
  have h : Nat.count Has777 12825 = 9316 := count_next hp r512 v512.down h
  have h : Nat.count Has777 12850 = 9340 := count_next hp r513 v513.down h
  have h : Nat.count Has777 12875 = 9365 := count_next hp r514 v514.down h
  have h : Nat.count Has777 12900 = 9389 := count_next hp r515 v515.down h
  have h : Nat.count Has777 12925 = 9414 := count_next hp r516 v516.down h
  have h : Nat.count Has777 12950 = 9439 := count_next hp r517 v517.down h
  have h : Nat.count Has777 12975 = 9464 := count_next hp r518 v518.down h
  have h : Nat.count Has777 13000 = 9488 := count_next hp r519 v519.down h
  have h : Nat.count Has777 13025 = 9511 := count_next hp r520 v520.down h
  have h : Nat.count Has777 13050 = 9534 := count_next hp r521 v521.down h
  have h : Nat.count Has777 13075 = 9559 := count_next hp r522 v522.down h
  have h : Nat.count Has777 13100 = 9584 := count_next hp r523 v523.down h
  have h : Nat.count Has777 13125 = 9608 := count_next hp r524 v524.down h
  have h : Nat.count Has777 13150 = 9632 := count_next hp r525 v525.down h
  have h : Nat.count Has777 13175 = 9657 := count_next hp r526 v526.down h
  have h : Nat.count Has777 13200 = 9682 := count_next hp r527 v527.down h
  have h : Nat.count Has777 13225 = 9707 := count_next hp r528 v528.down h
  have h : Nat.count Has777 13250 = 9732 := count_next hp r529 v529.down h
  have h : Nat.count Has777 13275 = 9756 := count_next hp r530 v530.down h
  have h : Nat.count Has777 13300 = 9780 := count_next hp r531 v531.down h
  have h : Nat.count Has777 13325 = 9805 := count_next hp r532 v532.down h
  have h : Nat.count Has777 13350 = 9828 := count_next hp r533 v533.down h
  have h : Nat.count Has777 13375 = 9852 := count_next hp r534 v534.down h
  have h : Nat.count Has777 13400 = 9876 := count_next hp r535 v535.down h
  have h : Nat.count Has777 13425 = 9899 := count_next hp r536 v536.down h
  have h : Nat.count Has777 13450 = 9924 := count_next hp r537 v537.down h
  have h : Nat.count Has777 13475 = 9949 := count_next hp r538 v538.down h
  have h : Nat.count Has777 13500 = 9973 := count_next hp r539 v539.down h
  have h : Nat.count Has777 13525 = 9998 := count_next hp r540 v540.down h
  have h : Nat.count Has777 13550 = 10022 := count_next hp r541 v541.down h
  have h : Nat.count Has777 13575 = 10047 := count_next hp r542 v542.down h
  have h : Nat.count Has777 13600 = 10070 := count_next hp r543 v543.down h
  have h : Nat.count Has777 13625 = 10095 := count_next hp r544 v544.down h
  have h : Nat.count Has777 13650 = 10119 := count_next hp r545 v545.down h
  have h : Nat.count Has777 13675 = 10144 := count_next hp r546 v546.down h
  have h : Nat.count Has777 13700 = 10169 := count_next hp r547 v547.down h
  have h : Nat.count Has777 13725 = 10194 := count_next hp r548 v548.down h
  have h : Nat.count Has777 13750 = 10216 := count_next hp r549 v549.down h
  have h : Nat.count Has777 13775 = 10241 := count_next hp r550 v550.down h
  have h : Nat.count Has777 13800 = 10266 := count_next hp r551 v551.down h
  have h : Nat.count Has777 13825 = 10291 := count_next hp r552 v552.down h
  have h : Nat.count Has777 13850 = 10316 := count_next hp r553 v553.down h
  have h : Nat.count Has777 13875 = 10341 := count_next hp r554 v554.down h
  have h : Nat.count Has777 13900 = 10366 := count_next hp r555 v555.down h
  have h : Nat.count Has777 13925 = 10391 := count_next hp r556 v556.down h
  have h : Nat.count Has777 13950 = 10413 := count_next hp r557 v557.down h
  have h : Nat.count Has777 13975 = 10437 := count_next hp r558 v558.down h
  have h : Nat.count Has777 14000 = 10462 := count_next hp r559 v559.down h
  have h : Nat.count Has777 14025 = 10487 := count_next hp r560 v560.down h
  have h : Nat.count Has777 14050 = 10512 := count_next hp r561 v561.down h
  have h : Nat.count Has777 14075 = 10535 := count_next hp r562 v562.down h
  have h : Nat.count Has777 14100 = 10560 := count_next hp r563 v563.down h
  have h : Nat.count Has777 14125 = 10585 := count_next hp r564 v564.down h
  have h : Nat.count Has777 14150 = 10608 := count_next hp r565 v565.down h
  have h : Nat.count Has777 14175 = 10633 := count_next hp r566 v566.down h
  have h : Nat.count Has777 14200 = 10657 := count_next hp r567 v567.down h
  have h : Nat.count Has777 14225 = 10682 := count_next hp r568 v568.down h
  have h : Nat.count Has777 14250 = 10707 := count_next hp r569 v569.down h
  have h : Nat.count Has777 14275 = 10731 := count_next hp r570 v570.down h
  have h : Nat.count Has777 14300 = 10756 := count_next hp r571 v571.down h
  have h : Nat.count Has777 14325 = 10781 := count_next hp r572 v572.down h
  have h : Nat.count Has777 14350 = 10806 := count_next hp r573 v573.down h
  have h : Nat.count Has777 14375 = 10830 := count_next hp r574 v574.down h
  have h : Nat.count Has777 14400 = 10853 := count_next hp r575 v575.down h
  have h : Nat.count Has777 14425 = 10878 := count_next hp r576 v576.down h
  have h : Nat.count Has777 14450 = 10903 := count_next hp r577 v577.down h
  have h : Nat.count Has777 14475 = 10928 := count_next hp r578 v578.down h
  have h : Nat.count Has777 14500 = 10951 := count_next hp r579 v579.down h
  have h : Nat.count Has777 14525 = 10976 := count_next hp r580 v580.down h
  have h : Nat.count Has777 14550 = 11001 := count_next hp r581 v581.down h
  have h : Nat.count Has777 14575 = 11026 := count_next hp r582 v582.down h
  have h : Nat.count Has777 14600 = 11051 := count_next hp r583 v583.down h
  have h : Nat.count Has777 14625 = 11076 := count_next hp r584 v584.down h
  have h : Nat.count Has777 14650 = 11101 := count_next hp r585 v585.down h
  have h : Nat.count Has777 14675 = 11125 := count_next hp r586 v586.down h
  have h : Nat.count Has777 14700 = 11149 := count_next hp r587 v587.down h
  have h : Nat.count Has777 14725 = 11173 := count_next hp r588 v588.down h
  have h : Nat.count Has777 14750 = 11198 := count_next hp r589 v589.down h
  have h : Nat.count Has777 14775 = 11223 := count_next hp r590 v590.down h
  have h : Nat.count Has777 14800 = 11248 := count_next hp r591 v591.down h
  have h : Nat.count Has777 14825 = 11272 := count_next hp r592 v592.down h
  have h : Nat.count Has777 14850 = 11297 := count_next hp r593 v593.down h
  have h : Nat.count Has777 14875 = 11321 := count_next hp r594 v594.down h
  have h : Nat.count Has777 14900 = 11346 := count_next hp r595 v595.down h
  have h : Nat.count Has777 14925 = 11371 := count_next hp r596 v596.down h
  have h : Nat.count Has777 14950 = 11396 := count_next hp r597 v597.down h
  have h : Nat.count Has777 14975 = 11420 := count_next hp r598 v598.down h
  have h : Nat.count Has777 15000 = 11444 := count_next hp r599 v599.down h
  have h : Nat.count Has777 15025 = 11468 := count_next hp r600 v600.down h
  have h : Nat.count Has777 15050 = 11490 := count_next hp r601 v601.down h
  have h : Nat.count Has777 15075 = 11514 := count_next hp r602 v602.down h
  have h : Nat.count Has777 15100 = 11538 := count_next hp r603 v603.down h
  have h : Nat.count Has777 15125 = 11563 := count_next hp r604 v604.down h
  have h : Nat.count Has777 15150 = 11587 := count_next hp r605 v605.down h
  have h : Nat.count Has777 15175 = 11612 := count_next hp r606 v606.down h
  have h : Nat.count Has777 15200 = 11637 := count_next hp r607 v607.down h
  have h : Nat.count Has777 15225 = 11661 := count_next hp r608 v608.down h
  have h : Nat.count Has777 15250 = 11685 := count_next hp r609 v609.down h
  have h : Nat.count Has777 15275 = 11710 := count_next hp r610 v610.down h
  have h : Nat.count Has777 15300 = 11735 := count_next hp r611 v611.down h
  have h : Nat.count Has777 15325 = 11759 := count_next hp r612 v612.down h
  have h : Nat.count Has777 15350 = 11783 := count_next hp r613 v613.down h
  have h : Nat.count Has777 15375 = 11808 := count_next hp r614 v614.down h
  have h : Nat.count Has777 15400 = 11833 := count_next hp r615 v615.down h
  have h : Nat.count Has777 15425 = 11858 := count_next hp r616 v616.down h
  have h : Nat.count Has777 15450 = 11883 := count_next hp r617 v617.down h
  have h : Nat.count Has777 15475 = 11908 := count_next hp r618 v618.down h
  have h : Nat.count Has777 15500 = 11932 := count_next hp r619 v619.down h
  have h : Nat.count Has777 15525 = 11956 := count_next hp r620 v620.down h
  have h : Nat.count Has777 15550 = 11981 := count_next hp r621 v621.down h
  have h : Nat.count Has777 15575 = 12006 := count_next hp r622 v622.down h
  have h : Nat.count Has777 15600 = 12031 := count_next hp r623 v623.down h
  have h : Nat.count Has777 15625 = 12054 := count_next hp r624 v624.down h
  have h : Nat.count Has777 15650 = 12078 := count_next hp r625 v625.down h
  have h : Nat.count Has777 15675 = 12103 := count_next hp r626 v626.down h
  have h : Nat.count Has777 15700 = 12128 := count_next hp r627 v627.down h
  have h : Nat.count Has777 15725 = 12151 := count_next hp r628 v628.down h
  have h : Nat.count Has777 15750 = 12176 := count_next hp r629 v629.down h
  have h : Nat.count Has777 15775 = 12201 := count_next hp r630 v630.down h
  have h : Nat.count Has777 15800 = 12226 := count_next hp r631 v631.down h
  have h : Nat.count Has777 15825 = 12251 := count_next hp r632 v632.down h
  have h : Nat.count Has777 15850 = 12276 := count_next hp r633 v633.down h
  have h : Nat.count Has777 15875 = 12300 := count_next hp r634 v634.down h
  have h : Nat.count Has777 15900 = 12325 := count_next hp r635 v635.down h
  have h : Nat.count Has777 15925 = 12350 := count_next hp r636 v636.down h
  have h : Nat.count Has777 15950 = 12375 := count_next hp r637 v637.down h
  have h : Nat.count Has777 15975 = 12400 := count_next hp r638 v638.down h
  have h : Nat.count Has777 16000 = 12424 := count_next hp r639 v639.down h
  have h : Nat.count Has777 16025 = 12448 := count_next hp r640 v640.down h
  have h : Nat.count Has777 16050 = 12473 := count_next hp r641 v641.down h
  have h : Nat.count Has777 16075 = 12498 := count_next hp r642 v642.down h
  have h : Nat.count Has777 16100 = 12523 := count_next hp r643 v643.down h
  have h : Nat.count Has777 16125 = 12548 := count_next hp r644 v644.down h
  have h : Nat.count Has777 16150 = 12573 := count_next hp r645 v645.down h
  have h : Nat.count Has777 16175 = 12597 := count_next hp r646 v646.down h
  have h : Nat.count Has777 16200 = 12622 := count_next hp r647 v647.down h
  have h : Nat.count Has777 16225 = 12646 := count_next hp r648 v648.down h
  have h : Nat.count Has777 16250 = 12671 := count_next hp r649 v649.down h
  have h : Nat.count Has777 16275 = 12696 := count_next hp r650 v650.down h
  have h : Nat.count Has777 16300 = 12721 := count_next hp r651 v651.down h
  have h : Nat.count Has777 16325 = 12746 := count_next hp r652 v652.down h
  have h : Nat.count Has777 16350 = 12771 := count_next hp r653 v653.down h
  have h : Nat.count Has777 16375 = 12796 := count_next hp r654 v654.down h
  have h : Nat.count Has777 16400 = 12820 := count_next hp r655 v655.down h
  have h : Nat.count Has777 16425 = 12845 := count_next hp r656 v656.down h
  have h : Nat.count Has777 16450 = 12870 := count_next hp r657 v657.down h
  have h : Nat.count Has777 16475 = 12894 := count_next hp r658 v658.down h
  have h : Nat.count Has777 16500 = 12919 := count_next hp r659 v659.down h
  have h : Nat.count Has777 16525 = 12944 := count_next hp r660 v660.down h
  have h : Nat.count Has777 16550 = 12969 := count_next hp r661 v661.down h
  have h : Nat.count Has777 16575 = 12994 := count_next hp r662 v662.down h
  have h : Nat.count Has777 16600 = 13019 := count_next hp r663 v663.down h
  have h : Nat.count Has777 16625 = 13043 := count_next hp r664 v664.down h
  have h : Nat.count Has777 16650 = 13067 := count_next hp r665 v665.down h
  have h : Nat.count Has777 16675 = 13091 := count_next hp r666 v666.down h
  have h : Nat.count Has777 16700 = 13116 := count_next hp r667 v667.down h
  have h : Nat.count Has777 16725 = 13140 := count_next hp r668 v668.down h
  have h : Nat.count Has777 16750 = 13165 := count_next hp r669 v669.down h
  have h : Nat.count Has777 16775 = 13187 := count_next hp r670 v670.down h
  have h : Nat.count Has777 16800 = 13212 := count_next hp r671 v671.down h
  have h : Nat.count Has777 16825 = 13236 := count_next hp r672 v672.down h
  have h : Nat.count Has777 16850 = 13261 := count_next hp r673 v673.down h
  have h : Nat.count Has777 16875 = 13286 := count_next hp r674 v674.down h
  have h : Nat.count Has777 16900 = 13310 := count_next hp r675 v675.down h
  have h : Nat.count Has777 16925 = 13334 := count_next hp r676 v676.down h
  have h : Nat.count Has777 16950 = 13359 := count_next hp r677 v677.down h
  have h : Nat.count Has777 16975 = 13384 := count_next hp r678 v678.down h
  have h : Nat.count Has777 17000 = 13408 := count_next hp r679 v679.down h
  have h : Nat.count Has777 17025 = 13433 := count_next hp r680 v680.down h
  have h : Nat.count Has777 17050 = 13458 := count_next hp r681 v681.down h
  have h : Nat.count Has777 17075 = 13482 := count_next hp r682 v682.down h
  have h : Nat.count Has777 17100 = 13507 := count_next hp r683 v683.down h
  have h : Nat.count Has777 17125 = 13532 := count_next hp r684 v684.down h
  have h : Nat.count Has777 17150 = 13557 := count_next hp r685 v685.down h
  have h : Nat.count Has777 17175 = 13581 := count_next hp r686 v686.down h
  have h : Nat.count Has777 17200 = 13606 := count_next hp r687 v687.down h
  have h : Nat.count Has777 17225 = 13631 := count_next hp r688 v688.down h
  have h : Nat.count Has777 17250 = 13656 := count_next hp r689 v689.down h
  have h : Nat.count Has777 17275 = 13681 := count_next hp r690 v690.down h
  have h : Nat.count Has777 17300 = 13706 := count_next hp r691 v691.down h
  have h : Nat.count Has777 17325 = 13731 := count_next hp r692 v692.down h
  have h : Nat.count Has777 17350 = 13756 := count_next hp r693 v693.down h
  have h : Nat.count Has777 17375 = 13781 := count_next hp r694 v694.down h
  have h : Nat.count Has777 17400 = 13806 := count_next hp r695 v695.down h
  have h : Nat.count Has777 17425 = 13831 := count_next hp r696 v696.down h
  have h : Nat.count Has777 17450 = 13855 := count_next hp r697 v697.down h
  have h : Nat.count Has777 17475 = 13879 := count_next hp r698 v698.down h
  have h : Nat.count Has777 17500 = 13904 := count_next hp r699 v699.down h
  have h : Nat.count Has777 17525 = 13929 := count_next hp r700 v700.down h
  have h : Nat.count Has777 17550 = 13954 := count_next hp r701 v701.down h
  have h : Nat.count Has777 17575 = 13979 := count_next hp r702 v702.down h
  have h : Nat.count Has777 17600 = 14003 := count_next hp r703 v703.down h
  have h : Nat.count Has777 17625 = 14028 := count_next hp r704 v704.down h
  have h : Nat.count Has777 17650 = 14053 := count_next hp r705 v705.down h
  have h : Nat.count Has777 17675 = 14078 := count_next hp r706 v706.down h
  have h : Nat.count Has777 17700 = 14103 := count_next hp r707 v707.down h
  have h : Nat.count Has777 17725 = 14128 := count_next hp r708 v708.down h
  have h : Nat.count Has777 17750 = 14153 := count_next hp r709 v709.down h
  have h : Nat.count Has777 17775 = 14178 := count_next hp r710 v710.down h
  have h : Nat.count Has777 17800 = 14202 := count_next hp r711 v711.down h
  have h : Nat.count Has777 17825 = 14227 := count_next hp r712 v712.down h
  have h : Nat.count Has777 17850 = 14252 := count_next hp r713 v713.down h
  have h : Nat.count Has777 17875 = 14277 := count_next hp r714 v714.down h
  have h : Nat.count Has777 17900 = 14302 := count_next hp r715 v715.down h
  have h : Nat.count Has777 17925 = 14327 := count_next hp r716 v716.down h
  have h : Nat.count Has777 17950 = 14352 := count_next hp r717 v717.down h
  have h : Nat.count Has777 17975 = 14377 := count_next hp r718 v718.down h
  have h : Nat.count Has777 18000 = 14401 := count_next hp r719 v719.down h
  have h : Nat.count Has777 18025 = 14426 := count_next hp r720 v720.down h
  have h : Nat.count Has777 18050 = 14451 := count_next hp r721 v721.down h
  have h : Nat.count Has777 18075 = 14476 := count_next hp r722 v722.down h
  have h : Nat.count Has777 18100 = 14501 := count_next hp r723 v723.down h
  have h : Nat.count Has777 18125 = 14526 := count_next hp r724 v724.down h
  have h : Nat.count Has777 18150 = 14551 := count_next hp r725 v725.down h
  have h : Nat.count Has777 18175 = 14576 := count_next hp r726 v726.down h
  have h : Nat.count Has777 18200 = 14601 := count_next hp r727 v727.down h
  have h : Nat.count Has777 18225 = 14626 := count_next hp r728 v728.down h
  have h : Nat.count Has777 18250 = 14651 := count_next hp r729 v729.down h
  have h : Nat.count Has777 18275 = 14676 := count_next hp r730 v730.down h
  have h : Nat.count Has777 18300 = 14701 := count_next hp r731 v731.down h
  have h : Nat.count Has777 18325 = 14726 := count_next hp r732 v732.down h
  have h : Nat.count Has777 18350 = 14751 := count_next hp r733 v733.down h
  have h : Nat.count Has777 18375 = 14775 := count_next hp r734 v734.down h
  have h : Nat.count Has777 18400 = 14800 := count_next hp r735 v735.down h
  have h : Nat.count Has777 18425 = 14825 := count_next hp r736 v736.down h
  have h : Nat.count Has777 18450 = 14849 := count_next hp r737 v737.down h
  have h : Nat.count Has777 18475 = 14874 := count_next hp r738 v738.down h
  have h : Nat.count Has777 18500 = 14899 := count_next hp r739 v739.down h
  have h : Nat.count Has777 18525 = 14924 := count_next hp r740 v740.down h
  have h : Nat.count Has777 18550 = 14949 := count_next hp r741 v741.down h
  have h : Nat.count Has777 18575 = 14974 := count_next hp r742 v742.down h
  have h : Nat.count Has777 18600 = 14999 := count_next hp r743 v743.down h
  have h : Nat.count Has777 18625 = 15024 := count_next hp r744 v744.down h
  have h : Nat.count Has777 18650 = 15049 := count_next hp r745 v745.down h
  have h : Nat.count Has777 18675 = 15074 := count_next hp r746 v746.down h
  have h : Nat.count Has777 18700 = 15099 := count_next hp r747 v747.down h
  have h : Nat.count Has777 18725 = 15124 := count_next hp r748 v748.down h
  have h : Nat.count Has777 18750 = 15149 := count_next hp r749 v749.down h
  have h : Nat.count Has777 18775 = 15174 := count_next hp r750 v750.down h
  have h : Nat.count Has777 18800 = 15199 := count_next hp r751 v751.down h
  have h : Nat.count Has777 18825 = 15223 := count_next hp r752 v752.down h
  have h : Nat.count Has777 18850 = 15247 := count_next hp r753 v753.down h
  have h : Nat.count Has777 18875 = 15272 := count_next hp r754 v754.down h
  have h : Nat.count Has777 18900 = 15297 := count_next hp r755 v755.down h
  have h : Nat.count Has777 18925 = 15322 := count_next hp r756 v756.down h
  have h : Nat.count Has777 18950 = 15347 := count_next hp r757 v757.down h
  have h : Nat.count Has777 18975 = 15372 := count_next hp r758 v758.down h
  have h : Nat.count Has777 19000 = 15397 := count_next hp r759 v759.down h
  have h : Nat.count Has777 19025 = 15422 := count_next hp r760 v760.down h
  have h : Nat.count Has777 19050 = 15447 := count_next hp r761 v761.down h
  have h : Nat.count Has777 19075 = 15472 := count_next hp r762 v762.down h
  have h : Nat.count Has777 19100 = 15497 := count_next hp r763 v763.down h
  have h : Nat.count Has777 19125 = 15522 := count_next hp r764 v764.down h
  have h : Nat.count Has777 19150 = 15547 := count_next hp r765 v765.down h
  have h : Nat.count Has777 19175 = 15572 := count_next hp r766 v766.down h
  have h : Nat.count Has777 19200 = 15597 := count_next hp r767 v767.down h
  have h : Nat.count Has777 19225 = 15621 := count_next hp r768 v768.down h
  have h : Nat.count Has777 19250 = 15646 := count_next hp r769 v769.down h
  have h : Nat.count Has777 19275 = 15671 := count_next hp r770 v770.down h
  have h : Nat.count Has777 19300 = 15696 := count_next hp r771 v771.down h
  have h : Nat.count Has777 19325 = 15721 := count_next hp r772 v772.down h
  have h : Nat.count Has777 19350 = 15745 := count_next hp r773 v773.down h
  have h : Nat.count Has777 19375 = 15770 := count_next hp r774 v774.down h
  have h : Nat.count Has777 19400 = 15795 := count_next hp r775 v775.down h
  have h : Nat.count Has777 19425 = 15820 := count_next hp r776 v776.down h
  have h : Nat.count Has777 19450 = 15845 := count_next hp r777 v777.down h
  have h : Nat.count Has777 19475 = 15870 := count_next hp r778 v778.down h
  have h : Nat.count Has777 19500 = 15895 := count_next hp r779 v779.down h
  have h : Nat.count Has777 19525 = 15920 := count_next hp r780 v780.down h
  have h : Nat.count Has777 19550 = 15944 := count_next hp r781 v781.down h
  have h : Nat.count Has777 19575 = 15969 := count_next hp r782 v782.down h
  have h : Nat.count Has777 19600 = 15994 := count_next hp r783 v783.down h
  have h : Nat.count Has777 19625 = 16019 := count_next hp r784 v784.down h
  have h : Nat.count Has777 19650 = 16044 := count_next hp r785 v785.down h
  have h : Nat.count Has777 19675 = 16069 := count_next hp r786 v786.down h
  have h : Nat.count Has777 19700 = 16094 := count_next hp r787 v787.down h
  have h : Nat.count Has777 19725 = 16119 := count_next hp r788 v788.down h
  have h : Nat.count Has777 19750 = 16144 := count_next hp r789 v789.down h
  have h : Nat.count Has777 19775 = 16169 := count_next hp r790 v790.down h
  have h : Nat.count Has777 19800 = 16194 := count_next hp r791 v791.down h
  have h : Nat.count Has777 19825 = 16219 := count_next hp r792 v792.down h
  have h : Nat.count Has777 19850 = 16244 := count_next hp r793 v793.down h
  have h : Nat.count Has777 19875 = 16269 := count_next hp r794 v794.down h
  have h : Nat.count Has777 19900 = 16294 := count_next hp r795 v795.down h
  have h : Nat.count Has777 19925 = 16319 := count_next hp r796 v796.down h
  have h : Nat.count Has777 19950 = 16344 := count_next hp r797 v797.down h
  have h : Nat.count Has777 19975 = 16369 := count_next hp r798 v798.down h
  have h : Nat.count Has777 20000 = 16394 := count_next hp r799 v799.down h
  have h : Nat.count Has777 20025 = 16418 := count_next hp r800 v800.down h
  have h : Nat.count Has777 20050 = 16443 := count_next hp r801 v801.down h
  have h : Nat.count Has777 20075 = 16468 := count_next hp r802 v802.down h
  have h : Nat.count Has777 20100 = 16493 := count_next hp r803 v803.down h
  have h : Nat.count Has777 20125 = 16518 := count_next hp r804 v804.down h
  have h : Nat.count Has777 20150 = 16543 := count_next hp r805 v805.down h
  have h : Nat.count Has777 20175 = 16568 := count_next hp r806 v806.down h
  have h : Nat.count Has777 20200 = 16593 := count_next hp r807 v807.down h
  have h : Nat.count Has777 20225 = 16617 := count_next hp r808 v808.down h
  have h : Nat.count Has777 20250 = 16642 := count_next hp r809 v809.down h
  have h : Nat.count Has777 20275 = 16667 := count_next hp r810 v810.down h
  have h : Nat.count Has777 20300 = 16692 := count_next hp r811 v811.down h
  have h : Nat.count Has777 20325 = 16717 := count_next hp r812 v812.down h
  have h : Nat.count Has777 20350 = 16742 := count_next hp r813 v813.down h
  have h : Nat.count Has777 20375 = 16767 := count_next hp r814 v814.down h
  have h : Nat.count Has777 20400 = 16792 := count_next hp r815 v815.down h
  have h : Nat.count Has777 20425 = 16817 := count_next hp r816 v816.down h
  have h : Nat.count Has777 20450 = 16842 := count_next hp r817 v817.down h
  have h : Nat.count Has777 20475 = 16867 := count_next hp r818 v818.down h
  have h : Nat.count Has777 20500 = 16892 := count_next hp r819 v819.down h
  have h : Nat.count Has777 20525 = 16917 := count_next hp r820 v820.down h
  have h : Nat.count Has777 20550 = 16942 := count_next hp r821 v821.down h
  have h : Nat.count Has777 20575 = 16967 := count_next hp r822 v822.down h
  have h : Nat.count Has777 20600 = 16992 := count_next hp r823 v823.down h
  have h : Nat.count Has777 20625 = 17017 := count_next hp r824 v824.down h
  have h : Nat.count Has777 20650 = 17042 := count_next hp r825 v825.down h
  have h : Nat.count Has777 20675 = 17067 := count_next hp r826 v826.down h
  have h : Nat.count Has777 20700 = 17092 := count_next hp r827 v827.down h
  have h : Nat.count Has777 20725 = 17117 := count_next hp r828 v828.down h
  have h : Nat.count Has777 20750 = 17142 := count_next hp r829 v829.down h
  have h : Nat.count Has777 20775 = 17166 := count_next hp r830 v830.down h
  have h : Nat.count Has777 20800 = 17191 := count_next hp r831 v831.down h
  have h : Nat.count Has777 20825 = 17216 := count_next hp r832 v832.down h
  have h : Nat.count Has777 20850 = 17241 := count_next hp r833 v833.down h
  have h : Nat.count Has777 20875 = 17265 := count_next hp r834 v834.down h
  have h : Nat.count Has777 20900 = 17290 := count_next hp r835 v835.down h
  have h : Nat.count Has777 20925 = 17315 := count_next hp r836 v836.down h
  have h : Nat.count Has777 20950 = 17340 := count_next hp r837 v837.down h
  have h : Nat.count Has777 20975 = 17364 := count_next hp r838 v838.down h
  have h : Nat.count Has777 21000 = 17389 := count_next hp r839 v839.down h
  have h : Nat.count Has777 21025 = 17414 := count_next hp r840 v840.down h
  have h : Nat.count Has777 21050 = 17439 := count_next hp r841 v841.down h
  have h : Nat.count Has777 21075 = 17464 := count_next hp r842 v842.down h
  have h : Nat.count Has777 21100 = 17489 := count_next hp r843 v843.down h
  have h : Nat.count Has777 21125 = 17514 := count_next hp r844 v844.down h
  have h : Nat.count Has777 21150 = 17539 := count_next hp r845 v845.down h
  have h : Nat.count Has777 21175 = 17564 := count_next hp r846 v846.down h
  have h : Nat.count Has777 21200 = 17589 := count_next hp r847 v847.down h
  have h : Nat.count Has777 21225 = 17613 := count_next hp r848 v848.down h
  have h : Nat.count Has777 21250 = 17638 := count_next hp r849 v849.down h
  have h : Nat.count Has777 21275 = 17663 := count_next hp r850 v850.down h
  have h : Nat.count Has777 21300 = 17688 := count_next hp r851 v851.down h
  have h : Nat.count Has777 21325 = 17713 := count_next hp r852 v852.down h
  have h : Nat.count Has777 21350 = 17738 := count_next hp r853 v853.down h
  have h : Nat.count Has777 21375 = 17763 := count_next hp r854 v854.down h
  have h : Nat.count Has777 21400 = 17788 := count_next hp r855 v855.down h
  have h : Nat.count Has777 21425 = 17813 := count_next hp r856 v856.down h
  have h : Nat.count Has777 21450 = 17838 := count_next hp r857 v857.down h
  have h : Nat.count Has777 21475 = 17863 := count_next hp r858 v858.down h
  have h : Nat.count Has777 21500 = 17888 := count_next hp r859 v859.down h
  have h : Nat.count Has777 21525 = 17913 := count_next hp r860 v860.down h
  have h : Nat.count Has777 21550 = 17938 := count_next hp r861 v861.down h
  have h : Nat.count Has777 21575 = 17963 := count_next hp r862 v862.down h
  have h : Nat.count Has777 21600 = 17988 := count_next hp r863 v863.down h
  have h : Nat.count Has777 21625 = 18013 := count_next hp r864 v864.down h
  have h : Nat.count Has777 21650 = 18038 := count_next hp r865 v865.down h
  have h : Nat.count Has777 21675 = 18063 := count_next hp r866 v866.down h
  have h : Nat.count Has777 21700 = 18088 := count_next hp r867 v867.down h
  have h : Nat.count Has777 21725 = 18113 := count_next hp r868 v868.down h
  have h : Nat.count Has777 21750 = 18138 := count_next hp r869 v869.down h
  have h : Nat.count Has777 21775 = 18163 := count_next hp r870 v870.down h
  have h : Nat.count Has777 21800 = 18188 := count_next hp r871 v871.down h
  have h : Nat.count Has777 21825 = 18212 := count_next hp r872 v872.down h
  have h : Nat.count Has777 21850 = 18237 := count_next hp r873 v873.down h
  have h : Nat.count Has777 21875 = 18262 := count_next hp r874 v874.down h
  have h : Nat.count Has777 21900 = 18287 := count_next hp r875 v875.down h
  have h : Nat.count Has777 21925 = 18312 := count_next hp r876 v876.down h
  have h : Nat.count Has777 21950 = 18337 := count_next hp r877 v877.down h
  have h : Nat.count Has777 21975 = 18362 := count_next hp r878 v878.down h
  have h : Nat.count Has777 22000 = 18387 := count_next hp r879 v879.down h
  have h : Nat.count Has777 22025 = 18412 := count_next hp r880 v880.down h
  have h : Nat.count Has777 22050 = 18437 := count_next hp r881 v881.down h
  have h : Nat.count Has777 22075 = 18462 := count_next hp r882 v882.down h
  have h : Nat.count Has777 22100 = 18487 := count_next hp r883 v883.down h
  have h : Nat.count Has777 22125 = 18512 := count_next hp r884 v884.down h
  have h : Nat.count Has777 22150 = 18537 := count_next hp r885 v885.down h
  have h : Nat.count Has777 22175 = 18562 := count_next hp r886 v886.down h
  have h : Nat.count Has777 22200 = 18587 := count_next hp r887 v887.down h
  have h : Nat.count Has777 22225 = 18612 := count_next hp r888 v888.down h
  have h : Nat.count Has777 22250 = 18637 := count_next hp r889 v889.down h
  have h : Nat.count Has777 22275 = 18662 := count_next hp r890 v890.down h
  have h : Nat.count Has777 22300 = 18687 := count_next hp r891 v891.down h
  have h : Nat.count Has777 22325 = 18712 := count_next hp r892 v892.down h
  have h : Nat.count Has777 22350 = 18737 := count_next hp r893 v893.down h
  have h : Nat.count Has777 22375 = 18762 := count_next hp r894 v894.down h
  have h : Nat.count Has777 22400 = 18786 := count_next hp r895 v895.down h
  have h : Nat.count Has777 22425 = 18811 := count_next hp r896 v896.down h
  have h : Nat.count Has777 22450 = 18836 := count_next hp r897 v897.down h
  have h : Nat.count Has777 22475 = 18861 := count_next hp r898 v898.down h
  have h : Nat.count Has777 22500 = 18886 := count_next hp r899 v899.down h
  have h : Nat.count Has777 22525 = 18911 := count_next hp r900 v900.down h
  have h : Nat.count Has777 22550 = 18936 := count_next hp r901 v901.down h
  have h : Nat.count Has777 22575 = 18961 := count_next hp r902 v902.down h
  have h : Nat.count Has777 22600 = 18986 := count_next hp r903 v903.down h
  have h : Nat.count Has777 22625 = 19010 := count_next hp r904 v904.down h
  have h : Nat.count Has777 22650 = 19035 := count_next hp r905 v905.down h
  have h : Nat.count Has777 22675 = 19060 := count_next hp r906 v906.down h
  have h : Nat.count Has777 22700 = 19085 := count_next hp r907 v907.down h
  have h : Nat.count Has777 22725 = 19110 := count_next hp r908 v908.down h
  have h : Nat.count Has777 22750 = 19135 := count_next hp r909 v909.down h
  have h : Nat.count Has777 22775 = 19160 := count_next hp r910 v910.down h
  have h : Nat.count Has777 22800 = 19185 := count_next hp r911 v911.down h
  have h : Nat.count Has777 22825 = 19210 := count_next hp r912 v912.down h
  have h : Nat.count Has777 22850 = 19235 := count_next hp r913 v913.down h
  have h : Nat.count Has777 22875 = 19260 := count_next hp r914 v914.down h
  have h : Nat.count Has777 22900 = 19285 := count_next hp r915 v915.down h
  have h : Nat.count Has777 22925 = 19310 := count_next hp r916 v916.down h
  have h : Nat.count Has777 22950 = 19334 := count_next hp r917 v917.down h
  have h : Nat.count Has777 22975 = 19359 := count_next hp r918 v918.down h
  have h : Nat.count Has777 23000 = 19384 := count_next hp r919 v919.down h
  have h : Nat.count Has777 23025 = 19409 := count_next hp r920 v920.down h
  have h : Nat.count Has777 23050 = 19434 := count_next hp r921 v921.down h
  have h : Nat.count Has777 23075 = 19459 := count_next hp r922 v922.down h
  have h : Nat.count Has777 23100 = 19484 := count_next hp r923 v923.down h
  have h : Nat.count Has777 23125 = 19509 := count_next hp r924 v924.down h
  have h : Nat.count Has777 23150 = 19534 := count_next hp r925 v925.down h
  have h : Nat.count Has777 23175 = 19559 := count_next hp r926 v926.down h
  have h : Nat.count Has777 23200 = 19584 := count_next hp r927 v927.down h
  have h : Nat.count Has777 23225 = 19609 := count_next hp r928 v928.down h
  have h : Nat.count Has777 23250 = 19634 := count_next hp r929 v929.down h
  have h : Nat.count Has777 23275 = 19659 := count_next hp r930 v930.down h
  have h : Nat.count Has777 23300 = 19684 := count_next hp r931 v931.down h
  have h : Nat.count Has777 23325 = 19709 := count_next hp r932 v932.down h
  have h : Nat.count Has777 23350 = 19734 := count_next hp r933 v933.down h
  have h : Nat.count Has777 23375 = 19759 := count_next hp r934 v934.down h
  have h : Nat.count Has777 23400 = 19784 := count_next hp r935 v935.down h
  have h : Nat.count Has777 23425 = 19809 := count_next hp r936 v936.down h
  have h : Nat.count Has777 23450 = 19834 := count_next hp r937 v937.down h
  have h : Nat.count Has777 23475 = 19859 := count_next hp r938 v938.down h
  have h : Nat.count Has777 23500 = 19884 := count_next hp r939 v939.down h
  have h : Nat.count Has777 23525 = 19909 := count_next hp r940 v940.down h
  have h : Nat.count Has777 23550 = 19934 := count_next hp r941 v941.down h
  have h : Nat.count Has777 23575 = 19959 := count_next hp r942 v942.down h
  have h : Nat.count Has777 23600 = 19984 := count_next hp r943 v943.down h
  have h : Nat.count Has777 23625 = 20009 := count_next hp r944 v944.down h
  have h : Nat.count Has777 23650 = 20034 := count_next hp r945 v945.down h
  have h : Nat.count Has777 23675 = 20059 := count_next hp r946 v946.down h
  have h : Nat.count Has777 23700 = 20084 := count_next hp r947 v947.down h
  have h : Nat.count Has777 23725 = 20109 := count_next hp r948 v948.down h
  have h : Nat.count Has777 23750 = 20134 := count_next hp r949 v949.down h
  have h : Nat.count Has777 23775 = 20159 := count_next hp r950 v950.down h
  have h : Nat.count Has777 23800 = 20184 := count_next hp r951 v951.down h
  have h : Nat.count Has777 23825 = 20209 := count_next hp r952 v952.down h
  have h : Nat.count Has777 23850 = 20234 := count_next hp r953 v953.down h
  have h : Nat.count Has777 23875 = 20259 := count_next hp r954 v954.down h
  have h : Nat.count Has777 23900 = 20284 := count_next hp r955 v955.down h
  have h : Nat.count Has777 23925 = 20309 := count_next hp r956 v956.down h
  have h : Nat.count Has777 23950 = 20334 := count_next hp r957 v957.down h
  have h : Nat.count Has777 23975 = 20359 := count_next hp r958 v958.down h
  have h : Nat.count Has777 24000 = 20384 := count_next hp r959 v959.down h
  have h : Nat.count Has777 24025 = 20409 := count_next hp r960 v960.down h
  have h : Nat.count Has777 24050 = 20434 := count_next hp r961 v961.down h
  have h : Nat.count Has777 24075 = 20458 := count_next hp r962 v962.down h
  have h : Nat.count Has777 24100 = 20483 := count_next hp r963 v963.down h
  have h : Nat.count Has777 24125 = 20508 := count_next hp r964 v964.down h
  have h : Nat.count Has777 24150 = 20533 := count_next hp r965 v965.down h
  have h : Nat.count Has777 24175 = 20558 := count_next hp r966 v966.down h
  have h : Nat.count Has777 24200 = 20583 := count_next hp r967 v967.down h
  have h : Nat.count Has777 24225 = 20608 := count_next hp r968 v968.down h
  have h : Nat.count Has777 24250 = 20633 := count_next hp r969 v969.down h
  have h : Nat.count Has777 24275 = 20658 := count_next hp r970 v970.down h
  have h : Nat.count Has777 24300 = 20683 := count_next hp r971 v971.down h
  have h : Nat.count Has777 24325 = 20708 := count_next hp r972 v972.down h
  have h : Nat.count Has777 24350 = 20733 := count_next hp r973 v973.down h
  have h : Nat.count Has777 24375 = 20757 := count_next hp r974 v974.down h
  have h : Nat.count Has777 24400 = 20782 := count_next hp r975 v975.down h
  have h : Nat.count Has777 24425 = 20807 := count_next hp r976 v976.down h
  have h : Nat.count Has777 24450 = 20832 := count_next hp r977 v977.down h
  have h : Nat.count Has777 24475 = 20857 := count_next hp r978 v978.down h
  have h : Nat.count Has777 24500 = 20882 := count_next hp r979 v979.down h
  have h : Nat.count Has777 24525 = 20907 := count_next hp r980 v980.down h
  have h : Nat.count Has777 24550 = 20932 := count_next hp r981 v981.down h
  have h : Nat.count Has777 24575 = 20957 := count_next hp r982 v982.down h
  have h : Nat.count Has777 24600 = 20982 := count_next hp r983 v983.down h
  have h : Nat.count Has777 24625 = 21007 := count_next hp r984 v984.down h
  have h : Nat.count Has777 24650 = 21032 := count_next hp r985 v985.down h
  have h : Nat.count Has777 24675 = 21057 := count_next hp r986 v986.down h
  have h : Nat.count Has777 24700 = 21082 := count_next hp r987 v987.down h
  have h : Nat.count Has777 24725 = 21107 := count_next hp r988 v988.down h
  have h : Nat.count Has777 24750 = 21132 := count_next hp r989 v989.down h
  have h : Nat.count Has777 24775 = 21157 := count_next hp r990 v990.down h
  have h : Nat.count Has777 24800 = 21182 := count_next hp r991 v991.down h
  have h : Nat.count Has777 24825 = 21207 := count_next hp r992 v992.down h
  have h : Nat.count Has777 24850 = 21232 := count_next hp r993 v993.down h
  have h : Nat.count Has777 24875 = 21257 := count_next hp r994 v994.down h
  have h : Nat.count Has777 24900 = 21282 := count_next hp r995 v995.down h
  have h : Nat.count Has777 24925 = 21307 := count_next hp r996 v996.down h
  have h : Nat.count Has777 24950 = 21332 := count_next hp r997 v997.down h
  have h : Nat.count Has777 24975 = 21357 := count_next hp r998 v998.down h
  have h : Nat.count Has777 25000 = 21382 := count_next hp r999 v999.down h
  have h : Nat.count Has777 25025 = 21407 := count_next hp r1000 v1000.down h
  have h : Nat.count Has777 25050 = 21432 := count_next hp r1001 v1001.down h
  have h : Nat.count Has777 25075 = 21457 := count_next hp r1002 v1002.down h
  have h : Nat.count Has777 25100 = 21482 := count_next hp r1003 v1003.down h
  have h : Nat.count Has777 25125 = 21507 := count_next hp r1004 v1004.down h
  have h : Nat.count Has777 25150 = 21531 := count_next hp r1005 v1005.down h
  have h : Nat.count Has777 25175 = 21556 := count_next hp r1006 v1006.down h
  have h : Nat.count Has777 25200 = 21581 := count_next hp r1007 v1007.down h
  have h : Nat.count Has777 25225 = 21606 := count_next hp r1008 v1008.down h
  have h : Nat.count Has777 25250 = 21631 := count_next hp r1009 v1009.down h
  have h : Nat.count Has777 25275 = 21656 := count_next hp r1010 v1010.down h
  have h : Nat.count Has777 25300 = 21681 := count_next hp r1011 v1011.down h
  have h : Nat.count Has777 25325 = 21706 := count_next hp r1012 v1012.down h
  have h : Nat.count Has777 25350 = 21731 := count_next hp r1013 v1013.down h
  have h : Nat.count Has777 25375 = 21756 := count_next hp r1014 v1014.down h
  have h : Nat.count Has777 25400 = 21781 := count_next hp r1015 v1015.down h
  have h : Nat.count Has777 25425 = 21806 := count_next hp r1016 v1016.down h
  have h : Nat.count Has777 25450 = 21831 := count_next hp r1017 v1017.down h
  have h : Nat.count Has777 25475 = 21856 := count_next hp r1018 v1018.down h
  have h : Nat.count Has777 25500 = 21881 := count_next hp r1019 v1019.down h
  have h : Nat.count Has777 25525 = 21906 := count_next hp r1020 v1020.down h
  have h : Nat.count Has777 25550 = 21930 := count_next hp r1021 v1021.down h
  have h : Nat.count Has777 25575 = 21955 := count_next hp r1022 v1022.down h
  have h : Nat.count Has777 25600 = 21980 := count_next hp r1023 v1023.down h
  have h : Nat.count Has777 25625 = 22005 := count_next hp r1024 v1024.down h
  have h : Nat.count Has777 25650 = 22029 := count_next hp r1025 v1025.down h
  have h : Nat.count Has777 25675 = 22054 := count_next hp r1026 v1026.down h
  have h : Nat.count Has777 25700 = 22079 := count_next hp r1027 v1027.down h
  have h : Nat.count Has777 25725 = 22104 := count_next hp r1028 v1028.down h
  have h : Nat.count Has777 25750 = 22129 := count_next hp r1029 v1029.down h
  have h : Nat.count Has777 25775 = 22154 := count_next hp r1030 v1030.down h
  have h : Nat.count Has777 25800 = 22179 := count_next hp r1031 v1031.down h
  have h : Nat.count Has777 25825 = 22204 := count_next hp r1032 v1032.down h
  have h : Nat.count Has777 25850 = 22229 := count_next hp r1033 v1033.down h
  have h : Nat.count Has777 25875 = 22254 := count_next hp r1034 v1034.down h
  have h : Nat.count Has777 25900 = 22279 := count_next hp r1035 v1035.down h
  have h : Nat.count Has777 25925 = 22304 := count_next hp r1036 v1036.down h
  have h : Nat.count Has777 25950 = 22329 := count_next hp r1037 v1037.down h
  have h : Nat.count Has777 25975 = 22354 := count_next hp r1038 v1038.down h
  have h : Nat.count Has777 26000 = 22379 := count_next hp r1039 v1039.down h
  have h : Nat.count Has777 26025 = 22404 := count_next hp r1040 v1040.down h
  have h : Nat.count Has777 26050 = 22429 := count_next hp r1041 v1041.down h
  have h : Nat.count Has777 26075 = 22454 := count_next hp r1042 v1042.down h
  have h : Nat.count Has777 26100 = 22479 := count_next hp r1043 v1043.down h
  have h : Nat.count Has777 26125 = 22504 := count_next hp r1044 v1044.down h
  have h : Nat.count Has777 26150 = 22529 := count_next hp r1045 v1045.down h
  have h : Nat.count Has777 26175 = 22554 := count_next hp r1046 v1046.down h
  have h : Nat.count Has777 26200 = 22579 := count_next hp r1047 v1047.down h
  have h : Nat.count Has777 26225 = 22604 := count_next hp r1048 v1048.down h
  have h : Nat.count Has777 26250 = 22629 := count_next hp r1049 v1049.down h
  have h : Nat.count Has777 26275 = 22654 := count_next hp r1050 v1050.down h
  have h : Nat.count Has777 26300 = 22679 := count_next hp r1051 v1051.down h
  have h : Nat.count Has777 26325 = 22704 := count_next hp r1052 v1052.down h
  have h : Nat.count Has777 26350 = 22729 := count_next hp r1053 v1053.down h
  have h : Nat.count Has777 26375 = 22754 := count_next hp r1054 v1054.down h
  have h : Nat.count Has777 26400 = 22779 := count_next hp r1055 v1055.down h
  have h : Nat.count Has777 26425 = 22804 := count_next hp r1056 v1056.down h
  have h : Nat.count Has777 26450 = 22829 := count_next hp r1057 v1057.down h
  have h : Nat.count Has777 26475 = 22854 := count_next hp r1058 v1058.down h
  have h : Nat.count Has777 26500 = 22879 := count_next hp r1059 v1059.down h
  have h : Nat.count Has777 26525 = 22904 := count_next hp r1060 v1060.down h
  have h : Nat.count Has777 26550 = 22929 := count_next hp r1061 v1061.down h
  have h : Nat.count Has777 26575 = 22954 := count_next hp r1062 v1062.down h
  have h : Nat.count Has777 26600 = 22979 := count_next hp r1063 v1063.down h
  have h : Nat.count Has777 26625 = 23004 := count_next hp r1064 v1064.down h
  have h : Nat.count Has777 26650 = 23029 := count_next hp r1065 v1065.down h
  have h : Nat.count Has777 26675 = 23054 := count_next hp r1066 v1066.down h
  have h : Nat.count Has777 26700 = 23079 := count_next hp r1067 v1067.down h
  have h : Nat.count Has777 26725 = 23104 := count_next hp r1068 v1068.down h
  have h : Nat.count Has777 26750 = 23129 := count_next hp r1069 v1069.down h
  have h : Nat.count Has777 26775 = 23154 := count_next hp r1070 v1070.down h
  have h : Nat.count Has777 26800 = 23179 := count_next hp r1071 v1071.down h
  have h : Nat.count Has777 26825 = 23204 := count_next hp r1072 v1072.down h
  have h : Nat.count Has777 26850 = 23229 := count_next hp r1073 v1073.down h
  have h : Nat.count Has777 26875 = 23254 := count_next hp r1074 v1074.down h
  have h : Nat.count Has777 26900 = 23279 := count_next hp r1075 v1075.down h
  have h : Nat.count Has777 26925 = 23304 := count_next hp r1076 v1076.down h
  have h : Nat.count Has777 26950 = 23329 := count_next hp r1077 v1077.down h
  have h : Nat.count Has777 26975 = 23354 := count_next hp r1078 v1078.down h
  have h : Nat.count Has777 27000 = 23379 := count_next hp r1079 v1079.down h
  have h : Nat.count Has777 27025 = 23404 := count_next hp r1080 v1080.down h
  have h : Nat.count Has777 27050 = 23429 := count_next hp r1081 v1081.down h
  have h : Nat.count Has777 27075 = 23454 := count_next hp r1082 v1082.down h
  have h : Nat.count Has777 27100 = 23479 := count_next hp r1083 v1083.down h
  have h : Nat.count Has777 27125 = 23504 := count_next hp r1084 v1084.down h
  have h : Nat.count Has777 27150 = 23529 := count_next hp r1085 v1085.down h
  have h : Nat.count Has777 27175 = 23554 := count_next hp r1086 v1086.down h
  have h : Nat.count Has777 27200 = 23579 := count_next hp r1087 v1087.down h
  have h : Nat.count Has777 27225 = 23604 := count_next hp r1088 v1088.down h
  have h : Nat.count Has777 27250 = 23629 := count_next hp r1089 v1089.down h
  have h : Nat.count Has777 27275 = 23654 := count_next hp r1090 v1090.down h
  have h : Nat.count Has777 27300 = 23679 := count_next hp r1091 v1091.down h
  have h : Nat.count Has777 27325 = 23704 := count_next hp r1092 v1092.down h
  have h : Nat.count Has777 27350 = 23729 := count_next hp r1093 v1093.down h
  have h : Nat.count Has777 27375 = 23754 := count_next hp r1094 v1094.down h
  have h : Nat.count Has777 27400 = 23779 := count_next hp r1095 v1095.down h
  have h : Nat.count Has777 27425 = 23804 := count_next hp r1096 v1096.down h
  have h : Nat.count Has777 27450 = 23829 := count_next hp r1097 v1097.down h
  have h : Nat.count Has777 27475 = 23854 := count_next hp r1098 v1098.down h
  have h : Nat.count Has777 27500 = 23879 := count_next hp r1099 v1099.down h
  have h : Nat.count Has777 27525 = 23904 := count_next hp r1100 v1100.down h
  have h : Nat.count Has777 27550 = 23929 := count_next hp r1101 v1101.down h
  have h : Nat.count Has777 27575 = 23954 := count_next hp r1102 v1102.down h
  have h : Nat.count Has777 27600 = 23978 := count_next hp r1103 v1103.down h
  have h : Nat.count Has777 27625 = 24003 := count_next hp r1104 v1104.down h
  have h : Nat.count Has777 27650 = 24028 := count_next hp r1105 v1105.down h
  have h : Nat.count Has777 27675 = 24053 := count_next hp r1106 v1106.down h
  have h : Nat.count Has777 27700 = 24078 := count_next hp r1107 v1107.down h
  have h : Nat.count Has777 27725 = 24103 := count_next hp r1108 v1108.down h
  have h : Nat.count Has777 27750 = 24128 := count_next hp r1109 v1109.down h
  have h : Nat.count Has777 27775 = 24153 := count_next hp r1110 v1110.down h
  have h : Nat.count Has777 27800 = 24178 := count_next hp r1111 v1111.down h
  have h : Nat.count Has777 27825 = 24203 := count_next hp r1112 v1112.down h
  have h : Nat.count Has777 27850 = 24228 := count_next hp r1113 v1113.down h
  have h : Nat.count Has777 27875 = 24253 := count_next hp r1114 v1114.down h
  have h : Nat.count Has777 27900 = 24278 := count_next hp r1115 v1115.down h
  have h : Nat.count Has777 27925 = 24303 := count_next hp r1116 v1116.down h
  have h : Nat.count Has777 27950 = 24328 := count_next hp r1117 v1117.down h
  have h : Nat.count Has777 27975 = 24353 := count_next hp r1118 v1118.down h
  have h : Nat.count Has777 28000 = 24378 := count_next hp r1119 v1119.down h
  have h : Nat.count Has777 28025 = 24403 := count_next hp r1120 v1120.down h
  have h : Nat.count Has777 28050 = 24428 := count_next hp r1121 v1121.down h
  have h : Nat.count Has777 28075 = 24453 := count_next hp r1122 v1122.down h
  have h : Nat.count Has777 28100 = 24478 := count_next hp r1123 v1123.down h
  have h : Nat.count Has777 28125 = 24503 := count_next hp r1124 v1124.down h
  have h : Nat.count Has777 28150 = 24528 := count_next hp r1125 v1125.down h
  have h : Nat.count Has777 28175 = 24553 := count_next hp r1126 v1126.down h
  have h : Nat.count Has777 28200 = 24578 := count_next hp r1127 v1127.down h
  have h : Nat.count Has777 28225 = 24603 := count_next hp r1128 v1128.down h
  have h : Nat.count Has777 28250 = 24628 := count_next hp r1129 v1129.down h
  have h : Nat.count Has777 28275 = 24653 := count_next hp r1130 v1130.down h
  have h : Nat.count Has777 28300 = 24678 := count_next hp r1131 v1131.down h
  have h : Nat.count Has777 28325 = 24703 := count_next hp r1132 v1132.down h
  have h : Nat.count Has777 28350 = 24728 := count_next hp r1133 v1133.down h
  have h : Nat.count Has777 28375 = 24753 := count_next hp r1134 v1134.down h
  have h : Nat.count Has777 28400 = 24778 := count_next hp r1135 v1135.down h
  have h : Nat.count Has777 28425 = 24803 := count_next hp r1136 v1136.down h
  have h : Nat.count Has777 28450 = 24828 := count_next hp r1137 v1137.down h
  have h : Nat.count Has777 28475 = 24853 := count_next hp r1138 v1138.down h
  have h : Nat.count Has777 28500 = 24878 := count_next hp r1139 v1139.down h
  have h : Nat.count Has777 28525 = 24903 := count_next hp r1140 v1140.down h
  have h : Nat.count Has777 28550 = 24928 := count_next hp r1141 v1141.down h
  have h : Nat.count Has777 28575 = 24953 := count_next hp r1142 v1142.down h
  have h : Nat.count Has777 28600 = 24978 := count_next hp r1143 v1143.down h
  have h : Nat.count Has777 28625 = 25003 := count_next hp r1144 v1144.down h
  have h : Nat.count Has777 28650 = 25028 := count_next hp r1145 v1145.down h
  have h : Nat.count Has777 28675 = 25053 := count_next hp r1146 v1146.down h
  have h : Nat.count Has777 28700 = 25078 := count_next hp r1147 v1147.down h
  have h : Nat.count Has777 28725 = 25103 := count_next hp r1148 v1148.down h
  have h : Nat.count Has777 28750 = 25128 := count_next hp r1149 v1149.down h
  have h : Nat.count Has777 28775 = 25153 := count_next hp r1150 v1150.down h
  have h : Nat.count Has777 28800 = 25178 := count_next hp r1151 v1151.down h
  have h : Nat.count Has777 28825 = 25203 := count_next hp r1152 v1152.down h
  have h : Nat.count Has777 28850 = 25228 := count_next hp r1153 v1153.down h
  have h : Nat.count Has777 28875 = 25253 := count_next hp r1154 v1154.down h
  have h : Nat.count Has777 28900 = 25278 := count_next hp r1155 v1155.down h
  have h : Nat.count Has777 28925 = 25303 := count_next hp r1156 v1156.down h
  have h : Nat.count Has777 28950 = 25328 := count_next hp r1157 v1157.down h
  have h : Nat.count Has777 28975 = 25353 := count_next hp r1158 v1158.down h
  have h : Nat.count Has777 29000 = 25378 := count_next hp r1159 v1159.down h
  have h : Nat.count Has777 29025 = 25403 := count_next hp r1160 v1160.down h
  have h : Nat.count Has777 29050 = 25428 := count_next hp r1161 v1161.down h
  have h : Nat.count Has777 29075 = 25453 := count_next hp r1162 v1162.down h
  have h : Nat.count Has777 29100 = 25478 := count_next hp r1163 v1163.down h
  have h : Nat.count Has777 29125 = 25503 := count_next hp r1164 v1164.down h
  have h : Nat.count Has777 29150 = 25528 := count_next hp r1165 v1165.down h
  have h : Nat.count Has777 29175 = 25553 := count_next hp r1166 v1166.down h
  have h : Nat.count Has777 29200 = 25578 := count_next hp r1167 v1167.down h
  have h : Nat.count Has777 29225 = 25603 := count_next hp r1168 v1168.down h
  have h : Nat.count Has777 29250 = 25628 := count_next hp r1169 v1169.down h
  have h : Nat.count Has777 29275 = 25653 := count_next hp r1170 v1170.down h
  have h : Nat.count Has777 29300 = 25678 := count_next hp r1171 v1171.down h
  have h : Nat.count Has777 29325 = 25703 := count_next hp r1172 v1172.down h
  have h : Nat.count Has777 29350 = 25728 := count_next hp r1173 v1173.down h
  have h : Nat.count Has777 29375 = 25753 := count_next hp r1174 v1174.down h
  have h : Nat.count Has777 29400 = 25778 := count_next hp r1175 v1175.down h
  have h : Nat.count Has777 29425 = 25803 := count_next hp r1176 v1176.down h
  have h : Nat.count Has777 29450 = 25828 := count_next hp r1177 v1177.down h
  have h : Nat.count Has777 29475 = 25853 := count_next hp r1178 v1178.down h
  have h : Nat.count Has777 29500 = 25878 := count_next hp r1179 v1179.down h
  have h : Nat.count Has777 29525 = 25903 := count_next hp r1180 v1180.down h
  have h : Nat.count Has777 29550 = 25928 := count_next hp r1181 v1181.down h
  have h : Nat.count Has777 29575 = 25952 := count_next hp r1182 v1182.down h
  have h : Nat.count Has777 29600 = 25977 := count_next hp r1183 v1183.down h
  have h : Nat.count Has777 29625 = 26002 := count_next hp r1184 v1184.down h
  have h : Nat.count Has777 29650 = 26027 := count_next hp r1185 v1185.down h
  have h : Nat.count Has777 29675 = 26052 := count_next hp r1186 v1186.down h
  have h : Nat.count Has777 29700 = 26077 := count_next hp r1187 v1187.down h
  have h : Nat.count Has777 29725 = 26102 := count_next hp r1188 v1188.down h
  have h : Nat.count Has777 29750 = 26127 := count_next hp r1189 v1189.down h
  have h : Nat.count Has777 29775 = 26152 := count_next hp r1190 v1190.down h
  have h : Nat.count Has777 29800 = 26177 := count_next hp r1191 v1191.down h
  have h : Nat.count Has777 29825 = 26202 := count_next hp r1192 v1192.down h
  have h : Nat.count Has777 29850 = 26227 := count_next hp r1193 v1193.down h
  have h : Nat.count Has777 29875 = 26252 := count_next hp r1194 v1194.down h
  have h : Nat.count Has777 29900 = 26277 := count_next hp r1195 v1195.down h
  have h : Nat.count Has777 29925 = 26302 := count_next hp r1196 v1196.down h
  have h : Nat.count Has777 29950 = 26327 := count_next hp r1197 v1197.down h
  have h : Nat.count Has777 29975 = 26352 := count_next hp r1198 v1198.down h
  have h : Nat.count Has777 30000 = 26377 := count_next hp r1199 v1199.down h
  have h : Nat.count Has777 30025 = 26402 := count_next hp r1200 v1200.down h
  have h : Nat.count Has777 30050 = 26427 := count_next hp r1201 v1201.down h
  have h : Nat.count Has777 30075 = 26452 := count_next hp r1202 v1202.down h
  have h : Nat.count Has777 30100 = 26477 := count_next hp r1203 v1203.down h
  have h : Nat.count Has777 30125 = 26502 := count_next hp r1204 v1204.down h
  have h : Nat.count Has777 30150 = 26527 := count_next hp r1205 v1205.down h
  have h : Nat.count Has777 30175 = 26552 := count_next hp r1206 v1206.down h
  have h : Nat.count Has777 30200 = 26577 := count_next hp r1207 v1207.down h
  have h : Nat.count Has777 30225 = 26602 := count_next hp r1208 v1208.down h
  have h : Nat.count Has777 30250 = 26627 := count_next hp r1209 v1209.down h
  have h : Nat.count Has777 30275 = 26652 := count_next hp r1210 v1210.down h
  have h : Nat.count Has777 30300 = 26677 := count_next hp r1211 v1211.down h
  have h : Nat.count Has777 30325 = 26702 := count_next hp r1212 v1212.down h
  have h : Nat.count Has777 30350 = 26727 := count_next hp r1213 v1213.down h
  have h : Nat.count Has777 30375 = 26752 := count_next hp r1214 v1214.down h
  have h : Nat.count Has777 30400 = 26777 := count_next hp r1215 v1215.down h
  have h : Nat.count Has777 30425 = 26802 := count_next hp r1216 v1216.down h
  have h : Nat.count Has777 30450 = 26827 := count_next hp r1217 v1217.down h
  have h : Nat.count Has777 30475 = 26852 := count_next hp r1218 v1218.down h
  have h : Nat.count Has777 30500 = 26877 := count_next hp r1219 v1219.down h
  have h : Nat.count Has777 30525 = 26902 := count_next hp r1220 v1220.down h
  have h : Nat.count Has777 30550 = 26927 := count_next hp r1221 v1221.down h
  have h : Nat.count Has777 30575 = 26952 := count_next hp r1222 v1222.down h
  have h : Nat.count Has777 30600 = 26977 := count_next hp r1223 v1223.down h
  have h : Nat.count Has777 30625 = 27002 := count_next hp r1224 v1224.down h
  have h : Nat.count Has777 30650 = 27027 := count_next hp r1225 v1225.down h
  have h : Nat.count Has777 30675 = 27052 := count_next hp r1226 v1226.down h
  have h : Nat.count Has777 30700 = 27077 := count_next hp r1227 v1227.down h
  have h : Nat.count Has777 30725 = 27102 := count_next hp r1228 v1228.down h
  have h : Nat.count Has777 30750 = 27127 := count_next hp r1229 v1229.down h
  have h : Nat.count Has777 30775 = 27152 := count_next hp r1230 v1230.down h
  have h : Nat.count Has777 30800 = 27177 := count_next hp r1231 v1231.down h
  have h : Nat.count Has777 30825 = 27202 := count_next hp r1232 v1232.down h
  have h : Nat.count Has777 30850 = 27227 := count_next hp r1233 v1233.down h
  have h : Nat.count Has777 30875 = 27252 := count_next hp r1234 v1234.down h
  have h : Nat.count Has777 30900 = 27277 := count_next hp r1235 v1235.down h
  have h : Nat.count Has777 30925 = 27302 := count_next hp r1236 v1236.down h
  have h : Nat.count Has777 30950 = 27327 := count_next hp r1237 v1237.down h
  have h : Nat.count Has777 30975 = 27352 := count_next hp r1238 v1238.down h
  have h : Nat.count Has777 31000 = 27377 := count_next hp r1239 v1239.down h
  have h : Nat.count Has777 31025 = 27402 := count_next hp r1240 v1240.down h
  have h : Nat.count Has777 31050 = 27427 := count_next hp r1241 v1241.down h
  have h : Nat.count Has777 31075 = 27452 := count_next hp r1242 v1242.down h
  have h : Nat.count Has777 31100 = 27477 := count_next hp r1243 v1243.down h
  have h : Nat.count Has777 31125 = 27502 := count_next hp r1244 v1244.down h
  have h : Nat.count Has777 31150 = 27527 := count_next hp r1245 v1245.down h
  have h : Nat.count Has777 31175 = 27552 := count_next hp r1246 v1246.down h
  have h : Nat.count Has777 31200 = 27577 := count_next hp r1247 v1247.down h
  have h : Nat.count Has777 31225 = 27602 := count_next hp r1248 v1248.down h
  have h : Nat.count Has777 31250 = 27627 := count_next hp r1249 v1249.down h
  have h : Nat.count Has777 31275 = 27652 := count_next hp r1250 v1250.down h
  have h : Nat.count Has777 31300 = 27677 := count_next hp r1251 v1251.down h
  have h : Nat.count Has777 31325 = 27702 := count_next hp r1252 v1252.down h
  have h : Nat.count Has777 31350 = 27727 := count_next hp r1253 v1253.down h
  have h : Nat.count Has777 31375 = 27752 := count_next hp r1254 v1254.down h
  have h : Nat.count Has777 31400 = 27777 := count_next hp r1255 v1255.down h
  have h : Nat.count Has777 31425 = 27802 := count_next hp r1256 v1256.down h
  have h : Nat.count Has777 31450 = 27827 := count_next hp r1257 v1257.down h
  have h : Nat.count Has777 31475 = 27852 := count_next hp r1258 v1258.down h
  have h : Nat.count Has777 31500 = 27877 := count_next hp r1259 v1259.down h
  have h : Nat.count Has777 31525 = 27902 := count_next hp r1260 v1260.down h
  have h : Nat.count Has777 31550 = 27927 := count_next hp r1261 v1261.down h
  have h : Nat.count Has777 31575 = 27952 := count_next hp r1262 v1262.down h
  have h : Nat.count Has777 31600 = 27977 := count_next hp r1263 v1263.down h
  have h : Nat.count Has777 31625 = 28002 := count_next hp r1264 v1264.down h
  have h : Nat.count Has777 31650 = 28027 := count_next hp r1265 v1265.down h
  have h : Nat.count Has777 31675 = 28052 := count_next hp r1266 v1266.down h
  have h : Nat.count Has777 31700 = 28077 := count_next hp r1267 v1267.down h
  have h : Nat.count Has777 31725 = 28102 := count_next hp r1268 v1268.down h
  have h : Nat.count Has777 31750 = 28127 := count_next hp r1269 v1269.down h
  have h : Nat.count Has777 31775 = 28152 := count_next hp r1270 v1270.down h
  have h : Nat.count Has777 31800 = 28177 := count_next hp r1271 v1271.down h
  have h : Nat.count Has777 31825 = 28202 := count_next hp r1272 v1272.down h
  have h : Nat.count Has777 31850 = 28227 := count_next hp r1273 v1273.down h
  have h : Nat.count Has777 31875 = 28252 := count_next hp r1274 v1274.down h
  have h : Nat.count Has777 31900 = 28277 := count_next hp r1275 v1275.down h
  have h : Nat.count Has777 31925 = 28302 := count_next hp r1276 v1276.down h
  have h : Nat.count Has777 31950 = 28327 := count_next hp r1277 v1277.down h
  have h : Nat.count Has777 31975 = 28352 := count_next hp r1278 v1278.down h
  have h : Nat.count Has777 32000 = 28377 := count_next hp r1279 v1279.down h
  have h : Nat.count Has777 32025 = 28402 := count_next hp r1280 v1280.down h
  have h : Nat.count Has777 32050 = 28427 := count_next hp r1281 v1281.down h
  have h : Nat.count Has777 32075 = 28452 := count_next hp r1282 v1282.down h
  have h : Nat.count Has777 32100 = 28477 := count_next hp r1283 v1283.down h
  have h : Nat.count Has777 32125 = 28502 := count_next hp r1284 v1284.down h
  have h : Nat.count Has777 32150 = 28527 := count_next hp r1285 v1285.down h
  have h : Nat.count Has777 32175 = 28552 := count_next hp r1286 v1286.down h
  have h : Nat.count Has777 32200 = 28577 := count_next hp r1287 v1287.down h
  have h : Nat.count Has777 32225 = 28602 := count_next hp r1288 v1288.down h
  have h : Nat.count Has777 32250 = 28627 := count_next hp r1289 v1289.down h
  have h : Nat.count Has777 32275 = 28652 := count_next hp r1290 v1290.down h
  have h : Nat.count Has777 32300 = 28677 := count_next hp r1291 v1291.down h
  have h : Nat.count Has777 32325 = 28702 := count_next hp r1292 v1292.down h
  have h : Nat.count Has777 32350 = 28727 := count_next hp r1293 v1293.down h
  have h : Nat.count Has777 32375 = 28752 := count_next hp r1294 v1294.down h
  have h : Nat.count Has777 32400 = 28777 := count_next hp r1295 v1295.down h
  have h : Nat.count Has777 32425 = 28802 := count_next hp r1296 v1296.down h
  have h : Nat.count Has777 32450 = 28827 := count_next hp r1297 v1297.down h
  have h : Nat.count Has777 32475 = 28852 := count_next hp r1298 v1298.down h
  have h : Nat.count Has777 32500 = 28877 := count_next hp r1299 v1299.down h
  have h : Nat.count Has777 32525 = 28902 := count_next hp r1300 v1300.down h
  have h : Nat.count Has777 32550 = 28927 := count_next hp r1301 v1301.down h
  have h : Nat.count Has777 32575 = 28952 := count_next hp r1302 v1302.down h
  have h : Nat.count Has777 32600 = 28977 := count_next hp r1303 v1303.down h
  have h : Nat.count Has777 32625 = 29002 := count_next hp r1304 v1304.down h
  have h : Nat.count Has777 32650 = 29027 := count_next hp r1305 v1305.down h
  have h : Nat.count Has777 32675 = 29052 := count_next hp r1306 v1306.down h
  have h : Nat.count Has777 32700 = 29077 := count_next hp r1307 v1307.down h
  have h : Nat.count Has777 32725 = 29102 := count_next hp r1308 v1308.down h
  have h : Nat.count Has777 32750 = 29127 := count_next hp r1309 v1309.down h
  have h : Nat.count Has777 32775 = 29152 := count_next hp r1310 v1310.down h
  have h : Nat.count Has777 32800 = 29177 := count_next hp r1311 v1311.down h
  have h : Nat.count Has777 32825 = 29202 := count_next hp r1312 v1312.down h
  have h : Nat.count Has777 32850 = 29227 := count_next hp r1313 v1313.down h
  have h : Nat.count Has777 32875 = 29252 := count_next hp r1314 v1314.down h
  have h : Nat.count Has777 32900 = 29277 := count_next hp r1315 v1315.down h
  have h : Nat.count Has777 32925 = 29302 := count_next hp r1316 v1316.down h
  have h : Nat.count Has777 32950 = 29327 := count_next hp r1317 v1317.down h
  have h : Nat.count Has777 32975 = 29352 := count_next hp r1318 v1318.down h
  have h : Nat.count Has777 33000 = 29377 := count_next hp r1319 v1319.down h
  have h : Nat.count Has777 33025 = 29402 := count_next hp r1320 v1320.down h
  have h : Nat.count Has777 33050 = 29427 := count_next hp r1321 v1321.down h
  have h : Nat.count Has777 33075 = 29452 := count_next hp r1322 v1322.down h
  have h : Nat.count Has777 33100 = 29477 := count_next hp r1323 v1323.down h
  have h : Nat.count Has777 33125 = 29502 := count_next hp r1324 v1324.down h
  have h : Nat.count Has777 33150 = 29527 := count_next hp r1325 v1325.down h
  have h : Nat.count Has777 33175 = 29552 := count_next hp r1326 v1326.down h
  have h : Nat.count Has777 33200 = 29577 := count_next hp r1327 v1327.down h
  have h : Nat.count Has777 33225 = 29602 := count_next hp r1328 v1328.down h
  have h : Nat.count Has777 33250 = 29627 := count_next hp r1329 v1329.down h
  have h : Nat.count Has777 33275 = 29652 := count_next hp r1330 v1330.down h
  have h : Nat.count Has777 33300 = 29677 := count_next hp r1331 v1331.down h
  have h : Nat.count Has777 33325 = 29702 := count_next hp r1332 v1332.down h
  have h : Nat.count Has777 33350 = 29727 := count_next hp r1333 v1333.down h
  have h : Nat.count Has777 33375 = 29752 := count_next hp r1334 v1334.down h
  have h : Nat.count Has777 33400 = 29777 := count_next hp r1335 v1335.down h
  have h : Nat.count Has777 33425 = 29802 := count_next hp r1336 v1336.down h
  have h : Nat.count Has777 33450 = 29827 := count_next hp r1337 v1337.down h
  have h : Nat.count Has777 33475 = 29852 := count_next hp r1338 v1338.down h
  have h : Nat.count Has777 33500 = 29877 := count_next hp r1339 v1339.down h
  have h : Nat.count Has777 33525 = 29902 := count_next hp r1340 v1340.down h
  have h : Nat.count Has777 33550 = 29927 := count_next hp r1341 v1341.down h
  have h : Nat.count Has777 33575 = 29952 := count_next hp r1342 v1342.down h
  have h : Nat.count Has777 33600 = 29977 := count_next hp r1343 v1343.down h
  have h : Nat.count Has777 33625 = 30002 := count_next hp r1344 v1344.down h
  have h : Nat.count Has777 33650 = 30027 := count_next hp r1345 v1345.down h
  have h : Nat.count Has777 33675 = 30052 := count_next hp r1346 v1346.down h
  have h : Nat.count Has777 33700 = 30077 := count_next hp r1347 v1347.down h
  have h : Nat.count Has777 33725 = 30102 := count_next hp r1348 v1348.down h
  have h : Nat.count Has777 33750 = 30127 := count_next hp r1349 v1349.down h
  have h : Nat.count Has777 33775 = 30152 := count_next hp r1350 v1350.down h
  have h : Nat.count Has777 33800 = 30177 := count_next hp r1351 v1351.down h
  have h : Nat.count Has777 33825 = 30202 := count_next hp r1352 v1352.down h
  have h : Nat.count Has777 33850 = 30227 := count_next hp r1353 v1353.down h
  have h : Nat.count Has777 33875 = 30252 := count_next hp r1354 v1354.down h
  have h : Nat.count Has777 33900 = 30277 := count_next hp r1355 v1355.down h
  have h : Nat.count Has777 33925 = 30302 := count_next hp r1356 v1356.down h
  have h : Nat.count Has777 33950 = 30327 := count_next hp r1357 v1357.down h
  have h : Nat.count Has777 33975 = 30352 := count_next hp r1358 v1358.down h
  have h : Nat.count Has777 34000 = 30377 := count_next hp r1359 v1359.down h
  have h : Nat.count Has777 34025 = 30402 := count_next hp r1360 v1360.down h
  have h : Nat.count Has777 34050 = 30427 := count_next hp r1361 v1361.down h
  have h : Nat.count Has777 34075 = 30452 := count_next hp r1362 v1362.down h
  have h : Nat.count Has777 34100 = 30477 := count_next hp r1363 v1363.down h
  have h : Nat.count Has777 34125 = 30502 := count_next hp r1364 v1364.down h
  have h : Nat.count Has777 34150 = 30527 := count_next hp r1365 v1365.down h
  have h : Nat.count Has777 34160 = 30536 := count_next hp r1366 v1366.down h
  exact h

end A328375Count

theorem OMA.solution : OMA.R_oeis_a328375_R1.H1 := A328375Count.all_count
