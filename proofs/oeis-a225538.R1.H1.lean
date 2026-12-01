import OMAReductions.R_oeis_a225538_R1

namespace OMA.A225538Proof

open OMA.S_oeis_a225538

-- Use structural recursion for the first digits and the general digit function thereafter.
def decimal : ℕ → ℕ → List ℕ
  | 0, n => Nat.digits 10 n
  | k + 1, n => if n = 0 then [] else n % 10 :: decimal k (n / 10)

theorem decimal_eq (k n : ℕ) : decimal k n = Nat.digits 10 n := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    by_cases h : n = 0
    · simp [decimal, h]
    · rw [decimal, if_neg h, ih, ← Nat.digits_eq_cons_digits_div (by decide) h]

def nextValue (n : ℕ) : ℕ :=
  n + 1 + Nat.ofDigits 10 (decimal 16 (n + 1)).reverse

def palindrome (n : ℕ) : Bool :=
  let ds := decimal 16 n
  ds.reverse == ds

def reaches : ℕ → ℕ → Bool
  | 0, _ => false
  | k + 1, n =>
    let v := nextValue n
    palindrome v || reaches k v

theorem reaches_sound {k n : ℕ} (h : reaches k n = true) :
    ∃ m : ℕ, 0 < m ∧ m ≤ k ∧ IsPal (step^[m] n) := by
  induction k generalizing n with
  | zero => simp [reaches] at h
  | succ k ih =>
    have hv : nextValue n = step n := by simp [nextValue, step, rev, decimal_eq]
    rw [reaches, Bool.or_eq_true, hv] at h
    rcases h with h | h
    · refine ⟨1, by omega, by omega, ?_⟩
      simpa [palindrome, decimal_eq, IsPal] using h
    · obtain ⟨m, hm, hb, hp⟩ := ih h
      exact ⟨m + 1, by omega, by omega, by rwa [Function.iterate_succ_apply]⟩

def ordinaryCheck (n : ℕ) : Bool :=
  decide (3983 < n ∨ n = 1895 ∨ n = 1985 ∨ n = 2894 ∨ n = 2984 ∨ n = 3893 ∨ n = 3983) ||
    reaches 23 n

-- At depth k, a block contains exactly the seeds with quotient n / 2^k equal to its index.
def block : ℕ → ℕ → Bool
  | 0, n => ordinaryCheck n
  | k + 1, n => block k (2 * n) && block k (2 * n + 1)

theorem block_sound {k b n : ℕ} (h : block k b = true)
    (hb : n / 2 ^ k = b) : ordinaryCheck n = true := by
  induction k generalizing b with
  | zero => simp_all [block]
  | succ k ih =>
    rw [block, Bool.and_eq_true] at h
    rw [pow_succ, ← Nat.div_div_eq_div_mul] at hb
    rcases (show n / 2 ^ k = 2 * b ∨ n / 2 ^ k = 2 * b + 1 by omega) with he | he
    · exact ih h.1 he
    · exact ih h.2 he

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem all_checked : block 12 0 = true := by decide +kernel

end OMA.A225538Proof

open OMA.A225538Proof

theorem OMA.solution : OMA.R_oeis_a225538_R1.H1 := by
  intro n hn he
  have hb : n / 2 ^ 12 = 0 := Nat.div_eq_of_lt (by omega)
  have hc := block_sound all_checked hb
  have hx : ¬(3983 < n ∨ n = 1895 ∨ n = 1985 ∨ n = 2894 ∨ n = 2984 ∨ n = 3893 ∨ n = 3983) :=
    fun h => h.elim (Nat.not_lt_of_ge hn) he
  simp only [ordinaryCheck, decide_eq_false hx, Bool.false_or] at hc
  obtain ⟨m, hm, hbound, hp⟩ := reaches_sound hc
  exact ⟨⟨m, by omega⟩, hm, hp⟩
