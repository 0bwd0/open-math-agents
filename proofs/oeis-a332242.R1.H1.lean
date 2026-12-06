import OMAReductions.R_oeis_a332242_R1
import Mathlib

-- Step oeis-a332242.R1.H1

open OMA.S_oeis_a332242

/-!
For 60 < k <= 10000 the number of non-zero decimal digits of k! is not k.

* 61 <= k <= 200: the exact count `nz 400 (k!)` is evaluated by the kernel (k! < 10^400 there).
* 201 <= k <= 10000: a lower bound `est k (k!)` on the count is evaluated and is larger than k.
  `est` drops the lowest k/4 digits (all the trailing zeros) and counts the non-zero digits among the
  next 80 * (k/72 + 3) digits: `tr` halves that slice with one division by a power of ten at each
  level, `v4` cuts an 80-digit piece into four 20-digit pieces, `w5` cuts those into five 4-digit
  blocks, and `lk` reads the count of a block from the table `T` (one hex digit per block value,
  checked against `nz 4` for all 10000 values). Every count of a part is at most the count of the
  whole (`nzd_split`), so no size bookkeeping is needed for soundness.
-/

namespace A332242H1

theorem nzd_zero : nonzeroDigits 0 = 0 := by simp [nonzeroDigits]

theorem nzd_step (x : ℕ) : nonzeroDigits x = (x % 10 + 8) / 9 + nonzeroDigits (x / 10) := by
  rcases Nat.eq_zero_or_pos x with rfl | hx
  · simp [nzd_zero]
  · have h := Nat.digits_def' (b := 10) (by norm_num) hx
    unfold nonzeroDigits
    rw [h, List.filter_cons]
    have hlt : x % 10 < 10 := Nat.mod_lt _ (by norm_num)
    by_cases h0 : x % 10 = 0
    · simp [h0]
    · have e : (x % 10 + 8) / 9 = 1 := by omega
      simp [h0, add_comm]; omega

theorem nzd_split (j : ℕ) : ∀ x : ℕ,
    nonzeroDigits x = nonzeroDigits (x % 10 ^ j) + nonzeroDigits (x / 10 ^ j) := by
  induction j with
  | zero => intro x; simp [Nat.mod_one, nzd_zero]
  | succ j ih =>
    intro x
    have e1 : x % 10 ^ (j + 1) % 10 = x % 10 :=
      Nat.mod_mod_of_dvd x (dvd_pow_self 10 (Nat.succ_ne_zero j))
    have e2 : x % 10 ^ (j + 1) / 10 = x / 10 % 10 ^ j := by
      rw [pow_succ']; exact Nat.mod_mul_right_div_self x 10 (10 ^ j)
    have e3 : x / 10 ^ (j + 1) = x / 10 / 10 ^ j := by
      rw [pow_succ', Nat.div_div_eq_div_mul]
    have s1 := nzd_step x
    have s2 := nzd_step (x % 10 ^ (j + 1))
    rw [e1, e2] at s2
    have s3 := ih (x / 10)
    rw [e3]
    omega

/-- Number of non-zero digits among the lowest `m` decimal digits. -/
def nz : ℕ → ℕ → ℕ
  | 0, _ => 0
  | m + 1, x => (x % 10 + 8) / 9 + nz m (x / 10)

theorem nz_eq : ∀ (m x : ℕ), x < 10 ^ m → nz m x = nonzeroDigits x
  | 0, x, h => by
    have h0 : x = 0 := by simpa using h
    subst h0; simp [nz, nzd_zero]
  | m + 1, x, h => by
    have h' : x / 10 < 10 ^ m := by
      rw [pow_succ] at h
      exact Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact h)
    rw [nz, nzd_step x, nz_eq m (x / 10) h']

def T : ℕ := 0x4444444443444444444344444444434444444443444444444344444444434444444443444444444344444444433333333332444444444344444444434444444443444444444344444444434444444443444444444344444444434444444443333333333244444444434444444443444444444344444444434444444443444444444344444444434444444443444444444333333333324444444443444444444344444444434444444443444444444344444444434444444443444444444344444444433333333332444444444344444444434444444443444444444344444444434444444443444444444344444444434444444443333333333244444444434444444443444444444344444444434444444443444444444344444444434444444443444444444333333333324444444443444444444344444444434444444443444444444344444444434444444443444444444344444444433333333332444444444344444444434444444443444444444344444444434444444443444444444344444444434444444443333333333244444444434444444443444444444344444444434444444443444444444344444444434444444443444444444333333333323333333332333333333233333333323333333332333333333233333333323333333332333333333233333333322222222221444444444344444444434444444443444444444344444444434444444443444444444344444444434444444443333333333244444444434444444443444444444344444444434444444443444444444344444444434444444443444444444333333333324444444443444444444344444444434444444443444444444344444444434444444443444444444344444444433333333332444444444344444444434444444443444444444344444444434444444443444444444344444444434444444443333333333244444444434444444443444444444344444444434444444443444444444344444444434444444443444444444333333333324444444443444444444344444444434444444443444444444344444444434444444443444444444344444444433333333332444444444344444444434444444443444444444344444444434444444443444444444344444444434444444443333333333244444444434444444443444444444344444444434444444443444444444344444444434444444443444444444333333333324444444443444444444344444444434444444443444444444344444444434444444443444444444344444444433333333332333333333233333333323333333332333333333233333333323333333332333333333233333333323333333332222222222144444444434444444443444444444344444444434444444443444444444344444444434444444443444444444333333333324444444443444444444344444444434444444443444444444344444444434444444443444444444344444444433333333332444444444344444444434444444443444444444344444444434444444443444444444344444444434444444443333333333244444444434444444443444444444344444444434444444443444444444344444444434444444443444444444333333333324444444443444444444344444444434444444443444444444344444444434444444443444444444344444444433333333332444444444344444444434444444443444444444344444444434444444443444444444344444444434444444443333333333244444444434444444443444444444344444444434444444443444444444344444444434444444443444444444333333333324444444443444444444344444444434444444443444444444344444444434444444443444444444344444444433333333332444444444344444444434444444443444444444344444444434444444443444444444344444444434444444443333333333233333333323333333332333333333233333333323333333332333333333233333333323333333332333333333222222222214444444443444444444344444444434444444443444444444344444444434444444443444444444344444444433333333332444444444344444444434444444443444444444344444444434444444443444444444344444444434444444443333333333244444444434444444443444444444344444444434444444443444444444344444444434444444443444444444333333333324444444443444444444344444444434444444443444444444344444444434444444443444444444344444444433333333332444444444344444444434444444443444444444344444444434444444443444444444344444444434444444443333333333244444444434444444443444444444344444444434444444443444444444344444444434444444443444444444333333333324444444443444444444344444444434444444443444444444344444444434444444443444444444344444444433333333332444444444344444444434444444443444444444344444444434444444443444444444344444444434444444443333333333244444444434444444443444444444344444444434444444443444444444344444444434444444443444444444333333333323333333332333333333233333333323333333332333333333233333333323333333332333333333233333333322222222221444444444344444444434444444443444444444344444444434444444443444444444344444444434444444443333333333244444444434444444443444444444344444444434444444443444444444344444444434444444443444444444333333333324444444443444444444344444444434444444443444444444344444444434444444443444444444344444444433333333332444444444344444444434444444443444444444344444444434444444443444444444344444444434444444443333333333244444444434444444443444444444344444444434444444443444444444344444444434444444443444444444333333333324444444443444444444344444444434444444443444444444344444444434444444443444444444344444444433333333332444444444344444444434444444443444444444344444444434444444443444444444344444444434444444443333333333244444444434444444443444444444344444444434444444443444444444344444444434444444443444444444333333333324444444443444444444344444444434444444443444444444344444444434444444443444444444344444444433333333332333333333233333333323333333332333333333233333333323333333332333333333233333333323333333332222222222144444444434444444443444444444344444444434444444443444444444344444444434444444443444444444333333333324444444443444444444344444444434444444443444444444344444444434444444443444444444344444444433333333332444444444344444444434444444443444444444344444444434444444443444444444344444444434444444443333333333244444444434444444443444444444344444444434444444443444444444344444444434444444443444444444333333333324444444443444444444344444444434444444443444444444344444444434444444443444444444344444444433333333332444444444344444444434444444443444444444344444444434444444443444444444344444444434444444443333333333244444444434444444443444444444344444444434444444443444444444344444444434444444443444444444333333333324444444443444444444344444444434444444443444444444344444444434444444443444444444344444444433333333332444444444344444444434444444443444444444344444444434444444443444444444344444444434444444443333333333233333333323333333332333333333233333333323333333332333333333233333333323333333332333333333222222222214444444443444444444344444444434444444443444444444344444444434444444443444444444344444444433333333332444444444344444444434444444443444444444344444444434444444443444444444344444444434444444443333333333244444444434444444443444444444344444444434444444443444444444344444444434444444443444444444333333333324444444443444444444344444444434444444443444444444344444444434444444443444444444344444444433333333332444444444344444444434444444443444444444344444444434444444443444444444344444444434444444443333333333244444444434444444443444444444344444444434444444443444444444344444444434444444443444444444333333333324444444443444444444344444444434444444443444444444344444444434444444443444444444344444444433333333332444444444344444444434444444443444444444344444444434444444443444444444344444444434444444443333333333244444444434444444443444444444344444444434444444443444444444344444444434444444443444444444333333333323333333332333333333233333333323333333332333333333233333333323333333332333333333233333333322222222221444444444344444444434444444443444444444344444444434444444443444444444344444444434444444443333333333244444444434444444443444444444344444444434444444443444444444344444444434444444443444444444333333333324444444443444444444344444444434444444443444444444344444444434444444443444444444344444444433333333332444444444344444444434444444443444444444344444444434444444443444444444344444444434444444443333333333244444444434444444443444444444344444444434444444443444444444344444444434444444443444444444333333333324444444443444444444344444444434444444443444444444344444444434444444443444444444344444444433333333332444444444344444444434444444443444444444344444444434444444443444444444344444444434444444443333333333244444444434444444443444444444344444444434444444443444444444344444444434444444443444444444333333333324444444443444444444344444444434444444443444444444344444444434444444443444444444344444444433333333332333333333233333333323333333332333333333233333333323333333332333333333233333333323333333332222222222144444444434444444443444444444344444444434444444443444444444344444444434444444443444444444333333333324444444443444444444344444444434444444443444444444344444444434444444443444444444344444444433333333332444444444344444444434444444443444444444344444444434444444443444444444344444444434444444443333333333244444444434444444443444444444344444444434444444443444444444344444444434444444443444444444333333333324444444443444444444344444444434444444443444444444344444444434444444443444444444344444444433333333332444444444344444444434444444443444444444344444444434444444443444444444344444444434444444443333333333244444444434444444443444444444344444444434444444443444444444344444444434444444443444444444333333333324444444443444444444344444444434444444443444444444344444444434444444443444444444344444444433333333332444444444344444444434444444443444444444344444444434444444443444444444344444444434444444443333333333233333333323333333332333333333233333333323333333332333333333233333333323333333332333333333222222222213333333332333333333233333333323333333332333333333233333333323333333332333333333233333333322222222221333333333233333333323333333332333333333233333333323333333332333333333233333333323333333332222222222133333333323333333332333333333233333333323333333332333333333233333333323333333332333333333222222222213333333332333333333233333333323333333332333333333233333333323333333332333333333233333333322222222221333333333233333333323333333332333333333233333333323333333332333333333233333333323333333332222222222133333333323333333332333333333233333333323333333332333333333233333333323333333332333333333222222222213333333332333333333233333333323333333332333333333233333333323333333332333333333233333333322222222221333333333233333333323333333332333333333233333333323333333332333333333233333333323333333332222222222133333333323333333332333333333233333333323333333332333333333233333333323333333332333333333222222222212222222221222222222122222222212222222221222222222122222222212222222221222222222122222222211111111110

/-- Count of non-zero digits of a block value `v < 10000`, read from the table. -/
def lk (v : ℕ) : ℕ := Nat.land (Nat.shiftRight T (Nat.mul 4 v)) 15

def tchk (a : ℕ) : ℕ → Bool
  | 0 => true
  | n + 1 => decide (lk (a + n) = nz 4 (a + n)) && tchk a n

theorem tchk_spec (a : ℕ) : ∀ n, tchk a n = true → ∀ v, a ≤ v → v < a + n → lk v = nz 4 v
  | 0, _, v, h1, h2 => by omega
  | n + 1, h, v, h1, h2 => by
    rw [tchk, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases Nat.lt_or_ge v (a + n) with h3 | h3
    · exact tchk_spec a n h.2 v h1 h3
    · have e : v = a + n := by omega
      subst e; exact h.1

set_option maxHeartbeats 0 in
theorem t0 : tchk 0 10000 = true := by decide +kernel

theorem lk_eq (v : ℕ) (h : v < 10000) : lk v = nonzeroDigits v := by
  rw [tchk_spec 0 10000 t0 v (by omega) (by omega)]
  exact nz_eq 4 v (lt_of_lt_of_eq h (by norm_num))

theorem sp4 (x : ℕ) : nonzeroDigits x = nonzeroDigits (x % 10000) + nonzeroDigits (x / 10000) := by
  have h := nzd_split 4 x
  have e : (10 : ℕ) ^ 4 = 10000 := by norm_num
  rw [e] at h; exact h

theorem sp20 (x : ℕ) : nonzeroDigits x =
    nonzeroDigits (x % 100000000000000000000) + nonzeroDigits (x / 100000000000000000000) := by
  have h := nzd_split 20 x
  have e : (10 : ℕ) ^ 20 = 100000000000000000000 := by norm_num
  rw [e] at h; exact h

/-- Count for the lowest four digits. -/
def blk (x : ℕ) : ℕ := lk (Nat.mod x 10000)

theorem blk_eq (x : ℕ) : blk x = nonzeroDigits (x % 10000) :=
  lk_eq (x % 10000) (Nat.mod_lt _ (by norm_num))

theorem stepA (x r : ℕ) (h : r ≤ nonzeroDigits (x / 10000)) : blk x + r ≤ nonzeroDigits x := by
  rw [sp4 x, blk_eq]; omega

/-- `w5` counts the lowest 20 digits, four at a time. -/
def w1 (x : ℕ) : ℕ := blk x
def w2 (x : ℕ) : ℕ := Nat.add (blk x) (w1 (Nat.div x 10000))
def w3 (x : ℕ) : ℕ := Nat.add (blk x) (w2 (Nat.div x 10000))
def w4 (x : ℕ) : ℕ := Nat.add (blk x) (w3 (Nat.div x 10000))
def w5 (x : ℕ) : ℕ := Nat.add (blk x) (w4 (Nat.div x 10000))

theorem w1_le (x : ℕ) : w1 x ≤ nonzeroDigits x := by
  have h := stepA x 0 (Nat.zero_le _)
  show blk x ≤ nonzeroDigits x
  omega

theorem w2_le (x : ℕ) : w2 x ≤ nonzeroDigits x := by
  show blk x + w1 (x / 10000) ≤ nonzeroDigits x
  exact stepA x _ (w1_le _)

theorem w3_le (x : ℕ) : w3 x ≤ nonzeroDigits x := by
  show blk x + w2 (x / 10000) ≤ nonzeroDigits x
  exact stepA x _ (w2_le _)

theorem w4_le (x : ℕ) : w4 x ≤ nonzeroDigits x := by
  show blk x + w3 (x / 10000) ≤ nonzeroDigits x
  exact stepA x _ (w3_le _)

theorem w5_le (x : ℕ) : w5 x ≤ nonzeroDigits x := by
  show blk x + w4 (x / 10000) ≤ nonzeroDigits x
  exact stepA x _ (w4_le _)

theorem stepB (x a r : ℕ) (ha : a ≤ nonzeroDigits (x % 100000000000000000000))
    (hr : r ≤ nonzeroDigits (x / 100000000000000000000)) : a + r ≤ nonzeroDigits x := by
  rw [sp20 x]; omega

/-- `v4` counts the lowest 80 digits, twenty at a time. -/
def v1 (x : ℕ) : ℕ := w5 x
def v2 (x : ℕ) : ℕ :=
  Nat.add (w5 (Nat.mod x 100000000000000000000)) (v1 (Nat.div x 100000000000000000000))
def v3 (x : ℕ) : ℕ :=
  Nat.add (w5 (Nat.mod x 100000000000000000000)) (v2 (Nat.div x 100000000000000000000))
def v4 (x : ℕ) : ℕ :=
  Nat.add (w5 (Nat.mod x 100000000000000000000)) (v3 (Nat.div x 100000000000000000000))

theorem v1_le (x : ℕ) : v1 x ≤ nonzeroDigits x := w5_le x

theorem v2_le (x : ℕ) : v2 x ≤ nonzeroDigits x := by
  show w5 (x % 100000000000000000000) + v1 (x / 100000000000000000000) ≤ nonzeroDigits x
  exact stepB x _ _ (w5_le _) (v1_le _)

theorem v3_le (x : ℕ) : v3 x ≤ nonzeroDigits x := by
  show w5 (x % 100000000000000000000) + v2 (x / 100000000000000000000) ≤ nonzeroDigits x
  exact stepB x _ _ (w5_le _) (v2_le _)

theorem v4_le (x : ℕ) : v4 x ≤ nonzeroDigits x := by
  show w5 (x % 100000000000000000000) + v3 (x / 100000000000000000000) ≤ nonzeroDigits x
  exact stepB x _ _ (w5_le _) (v3_le _)

theorem hp (j : ℕ) : Nat.pow 10 j = 10 ^ j := rfl

/-- Count over the lowest `80 * c` digits (for `c <= 2 ^ d`), by halving. -/
def tr : ℕ → ℕ → ℕ → ℕ
  | 0, _, x => v4 x
  | d + 1, c, x =>
    bif Nat.ble c 1 then v4 x
    else Nat.add (tr d (Nat.div c 2) (Nat.mod x (Nat.pow 10 (Nat.mul 80 (Nat.div c 2)))))
      (tr d (Nat.sub c (Nat.div c 2)) (Nat.div x (Nat.pow 10 (Nat.mul 80 (Nat.div c 2)))))

theorem tr_le : ∀ (d c x : ℕ), tr d c x ≤ nonzeroDigits x
  | 0, c, x => by rw [tr]; exact v4_le x
  | d + 1, c, x => by
    rw [tr]
    cases Nat.ble c 1
    · have h := nzd_split (80 * (c / 2)) x
      have h1 := tr_le d (c / 2) (x % 10 ^ (80 * (c / 2)))
      have h2 := tr_le d (c - c / 2) (x / 10 ^ (80 * (c / 2)))
      show tr d (c / 2) (x % 10 ^ (80 * (c / 2))) + tr d (c - c / 2) (x / 10 ^ (80 * (c / 2))) ≤
        nonzeroDigits x
      omega
    · exact v4_le x

def est (k f : ℕ) : ℕ :=
  tr 10 (Nat.add (Nat.div k 72) 3) (Nat.div f (Nat.pow 10 (Nat.div k 4)))

theorem est_le (k f : ℕ) : est k f ≤ nonzeroDigits f := by
  have h := nzd_split (k / 4) f
  have h2 := tr_le 10 (k / 72 + 3) (f / 10 ^ (k / 4))
  have h3 : est k f = tr 10 (k / 72 + 3) (f / 10 ^ (k / 4)) := rfl
  omega

def lp : ℕ → ℕ → ℕ → Bool
  | _, _, 0 => true
  | k, f, n + 1 => decide (k < est k f) && lp (k + 1) (f * (k + 1)) n

theorem lp_spec : ∀ (n k : ℕ), lp k k.factorial n = true →
    ∀ i, i < n → nonzeroDigits (k + i).factorial ≠ k + i
  | 0, k, _, i, hi => by omega
  | n + 1, k, h, i, hi => by
    rw [lp, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases i with _ | i
    · have h3 := est_le k k.factorial
      rw [Nat.add_zero]; omega
    · have e : k.factorial * (k + 1) = (k + 1).factorial := by rw [Nat.factorial_succ, mul_comm]
      rw [e] at h
      have h3 := lp_spec n (k + 1) h.2 i (by omega)
      have e2 : k + (i + 1) = k + 1 + i := by omega
      rw [e2]; exact h3

def lx (m : ℕ) : ℕ → ℕ → ℕ → Bool
  | _, _, 0 => true
  | k, f, n + 1 => (decide (f < Nat.pow 10 m) && decide (nz m f ≠ k)) && lx m (k + 1) (f * (k + 1)) n

theorem lx_spec (m : ℕ) : ∀ (n k : ℕ), lx m k k.factorial n = true →
    ∀ i, i < n → nonzeroDigits (k + i).factorial ≠ k + i
  | 0, k, _, i, hi => by omega
  | n + 1, k, h, i, hi => by
    rw [lx, Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq, hp] at h
    rcases i with _ | i
    · rw [Nat.add_zero, ← nz_eq m _ h.1.1]; exact h.1.2
    · have e : k.factorial * (k + 1) = (k + 1).factorial := by rw [Nat.factorial_succ, mul_comm]
      rw [e] at h
      have h3 := lx_spec m n (k + 1) h.2 i (by omega)
      have e2 : k + (i + 1) = k + 1 + i := by omega
      rw [e2]; exact h3

/-- Product of the `n` numbers `a + 1, ..., a + n` by halving (`d` levels). -/
def pr : ℕ → ℕ → ℕ → ℕ
  | 0, a, n => if n = 0 then 1 else a + 1
  | d + 1, a, n =>
    if n ≤ 1 then (if n = 0 then 1 else a + 1)
    else pr d a (n / 2) * pr d (a + n / 2) (n - n / 2)

theorem pr_base (a n : ℕ) (h : n ≤ 1) :
    a.factorial * (if n = 0 then 1 else a + 1) = (a + n).factorial := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h with rfl | rfl
  · simp
  · simp [Nat.factorial_succ, mul_comm]

theorem pr_spec : ∀ (d a n : ℕ), n ≤ 2 ^ d → a.factorial * pr d a n = (a + n).factorial
  | 0, a, n, h => by rw [pr]; exact pr_base a n (by simpa using h)
  | d + 1, a, n, h => by
    rw [pr]
    split
    · rename_i h1; exact pr_base a n h1
    · have h2 : 2 ^ (d + 1) = 2 * 2 ^ d := pow_succ' 2 d
      rw [← mul_assoc, pr_spec d a (n / 2) (by omega), pr_spec d (a + n / 2) (n - n / 2) (by omega)]
      congr 1; omega

def fact (a : ℕ) : ℕ := pr 14 0 a

theorem fact_eq (a : ℕ) (h : a ≤ 16384) : fact a = a.factorial := by
  have h1 := pr_spec 14 0 a (by norm_num; exact h)
  simpa [fact] using h1

theorem use (a n : ℕ) (ha : a ≤ 16384) (h : lp a (fact a) n = true) (k : ℕ) (h1 : a ≤ k)
    (h2 : k < a + n) : nonzeroDigits k.factorial ≠ k := by
  rw [fact_eq a ha] at h
  have h3 := lp_spec n a h (k - a) (by omega)
  have e : a + (k - a) = k := by omega
  rw [e] at h3; exact h3

theorem usex (m a n : ℕ) (ha : a ≤ 16384) (h : lx m a (fact a) n = true) (k : ℕ) (h1 : a ≤ k)
    (h2 : k < a + n) : nonzeroDigits k.factorial ≠ k := by
  rw [fact_eq a ha] at h
  have h3 := lx_spec m n a h (k - a) (by omega)
  have e : a + (k - a) = k := by omega
  rw [e] at h3; exact h3

set_option maxHeartbeats 0 in
theorem s0 : lx 400 61 (fact 61) 140 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem c0 : lp 201 (fact 201) 726 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem c1 : lp 927 (fact 927) 411 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem c2 : lp 1338 (fact 1338) 322 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem c3 : lp 1660 (fact 1660) 273 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem c4 : lp 1933 (fact 1933) 242 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem c5 : lp 2175 (fact 2175) 219 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem c6 : lp 2394 (fact 2394) 202 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem c7 : lp 2596 (fact 2596) 188 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem c8 : lp 2784 (fact 2784) 177 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem c9 : lp 2961 (fact 2961) 168 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem c10 : lp 3129 (fact 3129) 160 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem c11 : lp 3289 (fact 3289) 153 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem c12 : lp 3442 (fact 3442) 146 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem c13 : lp 3588 (fact 3588) 141 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem c14 : lp 3729 (fact 3729) 136 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem c15 : lp 3865 (fact 3865) 132 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem c16 : lp 3997 (fact 3997) 128 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem c17 : lp 4125 (fact 4125) 124 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem c18 : lp 4249 (fact 4249) 120 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem c19 : lp 4369 (fact 4369) 118 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem c20 : lp 4487 (fact 4487) 115 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem c21 : lp 4602 (fact 4602) 112 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem c22 : lp 4714 (fact 4714) 110 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem c23 : lp 4824 (fact 4824) 107 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem c24 : lp 4931 (fact 4931) 105 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem c25 : lp 5036 (fact 5036) 103 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem c26 : lp 5139 (fact 5139) 101 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem c27 : lp 5240 (fact 5240) 99 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem c28 : lp 5339 (fact 5339) 97 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem c29 : lp 5436 (fact 5436) 96 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem c30 : lp 5532 (fact 5532) 94 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem c31 : lp 5626 (fact 5626) 93 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem c32 : lp 5719 (fact 5719) 91 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem c33 : lp 5810 (fact 5810) 90 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem c34 : lp 5900 (fact 5900) 88 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem c35 : lp 5988 (fact 5988) 87 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem c36 : lp 6075 (fact 6075) 86 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem c37 : lp 6161 (fact 6161) 85 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem c38 : lp 6246 (fact 6246) 84 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem c39 : lp 6330 (fact 6330) 83 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem c40 : lp 6413 (fact 6413) 82 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem c41 : lp 6495 (fact 6495) 81 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem c42 : lp 6576 (fact 6576) 80 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem c43 : lp 6656 (fact 6656) 79 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem c44 : lp 6735 (fact 6735) 78 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem c45 : lp 6813 (fact 6813) 77 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem c46 : lp 6890 (fact 6890) 76 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem c47 : lp 6966 (fact 6966) 76 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem c48 : lp 7042 (fact 7042) 75 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem c49 : lp 7117 (fact 7117) 74 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem c50 : lp 7191 (fact 7191) 73 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem c51 : lp 7264 (fact 7264) 73 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem c52 : lp 7337 (fact 7337) 72 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem c53 : lp 7409 (fact 7409) 71 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem c54 : lp 7480 (fact 7480) 71 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem c55 : lp 7551 (fact 7551) 70 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem c56 : lp 7621 (fact 7621) 69 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem c57 : lp 7690 (fact 7690) 69 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem c58 : lp 7759 (fact 7759) 68 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem c59 : lp 7827 (fact 7827) 68 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem c60 : lp 7895 (fact 7895) 67 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem c61 : lp 7962 (fact 7962) 66 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem c62 : lp 8028 (fact 8028) 66 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem c63 : lp 8094 (fact 8094) 65 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem c64 : lp 8159 (fact 8159) 65 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem c65 : lp 8224 (fact 8224) 64 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem c66 : lp 8288 (fact 8288) 64 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem c67 : lp 8352 (fact 8352) 63 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem c68 : lp 8415 (fact 8415) 63 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem c69 : lp 8478 (fact 8478) 63 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem c70 : lp 8541 (fact 8541) 62 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem c71 : lp 8603 (fact 8603) 62 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem c72 : lp 8665 (fact 8665) 61 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem c73 : lp 8726 (fact 8726) 61 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem c74 : lp 8787 (fact 8787) 60 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem c75 : lp 8847 (fact 8847) 60 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem c76 : lp 8907 (fact 8907) 60 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem c77 : lp 8967 (fact 8967) 59 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem c78 : lp 9026 (fact 9026) 59 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem c79 : lp 9085 (fact 9085) 59 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem c80 : lp 9144 (fact 9144) 58 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem c81 : lp 9202 (fact 9202) 58 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem c82 : lp 9260 (fact 9260) 57 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem c83 : lp 9317 (fact 9317) 57 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem c84 : lp 9374 (fact 9374) 57 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem c85 : lp 9431 (fact 9431) 56 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem c86 : lp 9487 (fact 9487) 56 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem c87 : lp 9543 (fact 9543) 56 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem c88 : lp 9599 (fact 9599) 56 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem c89 : lp 9655 (fact 9655) 55 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem c90 : lp 9710 (fact 9710) 55 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem c91 : lp 9765 (fact 9765) 55 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem c92 : lp 9820 (fact 9820) 54 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem c93 : lp 9874 (fact 9874) 54 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem c94 : lp 9928 (fact 9928) 54 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem c95 : lp 9982 (fact 9982) 19 = true := by decide +kernel

theorem h1 : ∀ k : ℕ, 60 < k → k ≤ 10000 → nonzeroDigits k.factorial ≠ k := by
  intro k h60 h10
  by_cases hs : k < 201
  · exact usex 400 61 140 (by norm_num) s0 k (by omega) (by omega)
  by_cases g0 : k < 927
  · exact use 201 726 (by norm_num) c0 k (by omega) (by omega)
  by_cases g1 : k < 1338
  · exact use 927 411 (by norm_num) c1 k (by omega) (by omega)
  by_cases g2 : k < 1660
  · exact use 1338 322 (by norm_num) c2 k (by omega) (by omega)
  by_cases g3 : k < 1933
  · exact use 1660 273 (by norm_num) c3 k (by omega) (by omega)
  by_cases g4 : k < 2175
  · exact use 1933 242 (by norm_num) c4 k (by omega) (by omega)
  by_cases g5 : k < 2394
  · exact use 2175 219 (by norm_num) c5 k (by omega) (by omega)
  by_cases g6 : k < 2596
  · exact use 2394 202 (by norm_num) c6 k (by omega) (by omega)
  by_cases g7 : k < 2784
  · exact use 2596 188 (by norm_num) c7 k (by omega) (by omega)
  by_cases g8 : k < 2961
  · exact use 2784 177 (by norm_num) c8 k (by omega) (by omega)
  by_cases g9 : k < 3129
  · exact use 2961 168 (by norm_num) c9 k (by omega) (by omega)
  by_cases g10 : k < 3289
  · exact use 3129 160 (by norm_num) c10 k (by omega) (by omega)
  by_cases g11 : k < 3442
  · exact use 3289 153 (by norm_num) c11 k (by omega) (by omega)
  by_cases g12 : k < 3588
  · exact use 3442 146 (by norm_num) c12 k (by omega) (by omega)
  by_cases g13 : k < 3729
  · exact use 3588 141 (by norm_num) c13 k (by omega) (by omega)
  by_cases g14 : k < 3865
  · exact use 3729 136 (by norm_num) c14 k (by omega) (by omega)
  by_cases g15 : k < 3997
  · exact use 3865 132 (by norm_num) c15 k (by omega) (by omega)
  by_cases g16 : k < 4125
  · exact use 3997 128 (by norm_num) c16 k (by omega) (by omega)
  by_cases g17 : k < 4249
  · exact use 4125 124 (by norm_num) c17 k (by omega) (by omega)
  by_cases g18 : k < 4369
  · exact use 4249 120 (by norm_num) c18 k (by omega) (by omega)
  by_cases g19 : k < 4487
  · exact use 4369 118 (by norm_num) c19 k (by omega) (by omega)
  by_cases g20 : k < 4602
  · exact use 4487 115 (by norm_num) c20 k (by omega) (by omega)
  by_cases g21 : k < 4714
  · exact use 4602 112 (by norm_num) c21 k (by omega) (by omega)
  by_cases g22 : k < 4824
  · exact use 4714 110 (by norm_num) c22 k (by omega) (by omega)
  by_cases g23 : k < 4931
  · exact use 4824 107 (by norm_num) c23 k (by omega) (by omega)
  by_cases g24 : k < 5036
  · exact use 4931 105 (by norm_num) c24 k (by omega) (by omega)
  by_cases g25 : k < 5139
  · exact use 5036 103 (by norm_num) c25 k (by omega) (by omega)
  by_cases g26 : k < 5240
  · exact use 5139 101 (by norm_num) c26 k (by omega) (by omega)
  by_cases g27 : k < 5339
  · exact use 5240 99 (by norm_num) c27 k (by omega) (by omega)
  by_cases g28 : k < 5436
  · exact use 5339 97 (by norm_num) c28 k (by omega) (by omega)
  by_cases g29 : k < 5532
  · exact use 5436 96 (by norm_num) c29 k (by omega) (by omega)
  by_cases g30 : k < 5626
  · exact use 5532 94 (by norm_num) c30 k (by omega) (by omega)
  by_cases g31 : k < 5719
  · exact use 5626 93 (by norm_num) c31 k (by omega) (by omega)
  by_cases g32 : k < 5810
  · exact use 5719 91 (by norm_num) c32 k (by omega) (by omega)
  by_cases g33 : k < 5900
  · exact use 5810 90 (by norm_num) c33 k (by omega) (by omega)
  by_cases g34 : k < 5988
  · exact use 5900 88 (by norm_num) c34 k (by omega) (by omega)
  by_cases g35 : k < 6075
  · exact use 5988 87 (by norm_num) c35 k (by omega) (by omega)
  by_cases g36 : k < 6161
  · exact use 6075 86 (by norm_num) c36 k (by omega) (by omega)
  by_cases g37 : k < 6246
  · exact use 6161 85 (by norm_num) c37 k (by omega) (by omega)
  by_cases g38 : k < 6330
  · exact use 6246 84 (by norm_num) c38 k (by omega) (by omega)
  by_cases g39 : k < 6413
  · exact use 6330 83 (by norm_num) c39 k (by omega) (by omega)
  by_cases g40 : k < 6495
  · exact use 6413 82 (by norm_num) c40 k (by omega) (by omega)
  by_cases g41 : k < 6576
  · exact use 6495 81 (by norm_num) c41 k (by omega) (by omega)
  by_cases g42 : k < 6656
  · exact use 6576 80 (by norm_num) c42 k (by omega) (by omega)
  by_cases g43 : k < 6735
  · exact use 6656 79 (by norm_num) c43 k (by omega) (by omega)
  by_cases g44 : k < 6813
  · exact use 6735 78 (by norm_num) c44 k (by omega) (by omega)
  by_cases g45 : k < 6890
  · exact use 6813 77 (by norm_num) c45 k (by omega) (by omega)
  by_cases g46 : k < 6966
  · exact use 6890 76 (by norm_num) c46 k (by omega) (by omega)
  by_cases g47 : k < 7042
  · exact use 6966 76 (by norm_num) c47 k (by omega) (by omega)
  by_cases g48 : k < 7117
  · exact use 7042 75 (by norm_num) c48 k (by omega) (by omega)
  by_cases g49 : k < 7191
  · exact use 7117 74 (by norm_num) c49 k (by omega) (by omega)
  by_cases g50 : k < 7264
  · exact use 7191 73 (by norm_num) c50 k (by omega) (by omega)
  by_cases g51 : k < 7337
  · exact use 7264 73 (by norm_num) c51 k (by omega) (by omega)
  by_cases g52 : k < 7409
  · exact use 7337 72 (by norm_num) c52 k (by omega) (by omega)
  by_cases g53 : k < 7480
  · exact use 7409 71 (by norm_num) c53 k (by omega) (by omega)
  by_cases g54 : k < 7551
  · exact use 7480 71 (by norm_num) c54 k (by omega) (by omega)
  by_cases g55 : k < 7621
  · exact use 7551 70 (by norm_num) c55 k (by omega) (by omega)
  by_cases g56 : k < 7690
  · exact use 7621 69 (by norm_num) c56 k (by omega) (by omega)
  by_cases g57 : k < 7759
  · exact use 7690 69 (by norm_num) c57 k (by omega) (by omega)
  by_cases g58 : k < 7827
  · exact use 7759 68 (by norm_num) c58 k (by omega) (by omega)
  by_cases g59 : k < 7895
  · exact use 7827 68 (by norm_num) c59 k (by omega) (by omega)
  by_cases g60 : k < 7962
  · exact use 7895 67 (by norm_num) c60 k (by omega) (by omega)
  by_cases g61 : k < 8028
  · exact use 7962 66 (by norm_num) c61 k (by omega) (by omega)
  by_cases g62 : k < 8094
  · exact use 8028 66 (by norm_num) c62 k (by omega) (by omega)
  by_cases g63 : k < 8159
  · exact use 8094 65 (by norm_num) c63 k (by omega) (by omega)
  by_cases g64 : k < 8224
  · exact use 8159 65 (by norm_num) c64 k (by omega) (by omega)
  by_cases g65 : k < 8288
  · exact use 8224 64 (by norm_num) c65 k (by omega) (by omega)
  by_cases g66 : k < 8352
  · exact use 8288 64 (by norm_num) c66 k (by omega) (by omega)
  by_cases g67 : k < 8415
  · exact use 8352 63 (by norm_num) c67 k (by omega) (by omega)
  by_cases g68 : k < 8478
  · exact use 8415 63 (by norm_num) c68 k (by omega) (by omega)
  by_cases g69 : k < 8541
  · exact use 8478 63 (by norm_num) c69 k (by omega) (by omega)
  by_cases g70 : k < 8603
  · exact use 8541 62 (by norm_num) c70 k (by omega) (by omega)
  by_cases g71 : k < 8665
  · exact use 8603 62 (by norm_num) c71 k (by omega) (by omega)
  by_cases g72 : k < 8726
  · exact use 8665 61 (by norm_num) c72 k (by omega) (by omega)
  by_cases g73 : k < 8787
  · exact use 8726 61 (by norm_num) c73 k (by omega) (by omega)
  by_cases g74 : k < 8847
  · exact use 8787 60 (by norm_num) c74 k (by omega) (by omega)
  by_cases g75 : k < 8907
  · exact use 8847 60 (by norm_num) c75 k (by omega) (by omega)
  by_cases g76 : k < 8967
  · exact use 8907 60 (by norm_num) c76 k (by omega) (by omega)
  by_cases g77 : k < 9026
  · exact use 8967 59 (by norm_num) c77 k (by omega) (by omega)
  by_cases g78 : k < 9085
  · exact use 9026 59 (by norm_num) c78 k (by omega) (by omega)
  by_cases g79 : k < 9144
  · exact use 9085 59 (by norm_num) c79 k (by omega) (by omega)
  by_cases g80 : k < 9202
  · exact use 9144 58 (by norm_num) c80 k (by omega) (by omega)
  by_cases g81 : k < 9260
  · exact use 9202 58 (by norm_num) c81 k (by omega) (by omega)
  by_cases g82 : k < 9317
  · exact use 9260 57 (by norm_num) c82 k (by omega) (by omega)
  by_cases g83 : k < 9374
  · exact use 9317 57 (by norm_num) c83 k (by omega) (by omega)
  by_cases g84 : k < 9431
  · exact use 9374 57 (by norm_num) c84 k (by omega) (by omega)
  by_cases g85 : k < 9487
  · exact use 9431 56 (by norm_num) c85 k (by omega) (by omega)
  by_cases g86 : k < 9543
  · exact use 9487 56 (by norm_num) c86 k (by omega) (by omega)
  by_cases g87 : k < 9599
  · exact use 9543 56 (by norm_num) c87 k (by omega) (by omega)
  by_cases g88 : k < 9655
  · exact use 9599 56 (by norm_num) c88 k (by omega) (by omega)
  by_cases g89 : k < 9710
  · exact use 9655 55 (by norm_num) c89 k (by omega) (by omega)
  by_cases g90 : k < 9765
  · exact use 9710 55 (by norm_num) c90 k (by omega) (by omega)
  by_cases g91 : k < 9820
  · exact use 9765 55 (by norm_num) c91 k (by omega) (by omega)
  by_cases g92 : k < 9874
  · exact use 9820 54 (by norm_num) c92 k (by omega) (by omega)
  by_cases g93 : k < 9928
  · exact use 9874 54 (by norm_num) c93 k (by omega) (by omega)
  by_cases g94 : k < 9982
  · exact use 9928 54 (by norm_num) c94 k (by omega) (by omega)
  exact use 9982 19 (by norm_num) c95 k (by omega) (by omega)

end A332242H1

theorem OMA.solution : OMA.R_oeis_a332242_R1.H1 := A332242H1.h1
