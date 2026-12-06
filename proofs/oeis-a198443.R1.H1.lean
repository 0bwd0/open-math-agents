import OMAReductions.R_oeis_a198443_R1
import Mathlib

/-!
# oeis-a198443.R1.H1: the record bound for bases up to 1023

For each row `i < 31` and base `xs[i] ≤ x ≤ 1023` the kernel computes a candidate square root
`s` of `n = x^5` by a fuelled Newton iteration, checks `s^2 ≤ n < (s+1)^2` (so `s = Nat.sqrt n`
by `Nat.eq_sqrt`), and checks `ds[i] + n ≤ (s+1)^2`. The range of `x` is split in four chunks.
-/

namespace OMA.A198443H1

open OMA.S_oeis_a198443

def newton (n : ℕ) : ℕ → ℕ → ℕ
  | 0, x => x
  | f + 1, x => if (x + n / x) / 2 < x then newton n f ((x + n / x) / 2) else x

def isq (n : ℕ) : ℕ := if n = 0 then 0 else newton n 200 n

def chk (d x : ℕ) : Bool :=
  decide (isq (x ^ 5) * isq (x ^ 5) ≤ x ^ 5) && decide (x ^ 5 < (isq (x ^ 5) + 1) * (isq (x ^ 5) + 1)) &&
    decide (d + x ^ 5 ≤ (isq (x ^ 5) + 1) ^ 2)

def rowok (c : ℕ) : Bool :=
  (List.range 31).all fun i => (List.range' (256 * c) 256).all fun x =>
    !decide (xs.getD i 0 ≤ x) || chk (ds.getD i 0) x

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma r0 : rowok 0 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma r1 : rowok 1 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma r2 : rowok 2 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma r3 : rowok 3 = true := by decide +kernel

lemma chk_sound (d x : ℕ) (h : chk d x = true) : d + x ^ 5 ≤ (Nat.sqrt (x ^ 5) + 1) ^ 2 := by
  simp only [chk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have e : isq (x ^ 5) = Nat.sqrt (x ^ 5) := Nat.eq_sqrt.mpr ⟨h1, h2⟩
  rw [← e]
  exact h3

end OMA.A198443H1

open OMA.A198443H1 OMA.S_oeis_a198443 in
theorem OMA.solution : OMA.R_oeis_a198443_R1.H1 := by
  intro i hi x hx hx2
  have hc : rowok (x / 256) = true := by
    rcases (by omega : x / 256 = 0 ∨ x / 256 = 1 ∨ x / 256 = 2 ∨ x / 256 = 3) with h | h | h | h
    · rw [h]; exact r0
    · rw [h]; exact r1
    · rw [h]; exact r2
    · rw [h]; exact r3
  unfold rowok at hc
  have h1 := List.all_eq_true.mp hc i (List.mem_range.mpr hi)
  have h2 := List.all_eq_true.mp h1 x (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  have hx' : decide (xs.getD i 0 ≤ x) = true := decide_eq_true hx
  rw [hx', Bool.not_true, Bool.false_or] at h2
  exact chk_sound _ _ h2
