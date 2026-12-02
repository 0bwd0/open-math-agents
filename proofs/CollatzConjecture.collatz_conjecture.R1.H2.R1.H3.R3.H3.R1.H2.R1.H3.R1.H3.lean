import OMAReductions.R_CollatzConjecture_collatz_conjecture_R1_H2_R1_H3_R3_H3_R1_H2_R1_H3_R1

-- Step CollatzConjecture.collatz_conjecture.R1.H2.R1.H3.R3.H3.R1.H2.R1.H3.R1.H3
-- Credit: @jarrettbranch

/-! Finite check: every `n` in `[1200000, 1510000)` drops below itself within 400 Collatz steps
(maximum stopping time in this range is 349). The sieve hypothesis is not needed.
Checked by kernel evaluation (`decide +kernel`) of a Boolean checker proved sound below. -/

open CollatzConjecture

namespace OMAProofStep3

def cstep (x : ℕ) : ℕ :=
  if Nat.beq (x % 2) 0 then x / 2 else 3 * x + 1

lemma cstep_eq (x : ℕ) : cstep x = CollatzConjecture.collatzStep x := by
  unfold cstep CollatzConjecture.collatzStep
  cases h : Nat.beq (x % 2) 0
  · have hne : x % 2 ≠ 0 := by intro he; rw [he] at h; simp at h
    have ho : ¬ Even x := by rw [Nat.even_iff]; omega
    simp [ho]
  · have he : Even x := Nat.even_iff.mpr (Nat.beq_eq.mp h)
    simp [he]

def dropsBelow (target : ℕ) : ℕ → ℕ → Bool
  | 0, x => Nat.blt x target
  | fuel + 1, x => if Nat.blt x target then true else dropsBelow target fuel (cstep x)

lemma dropsBelow_sound (target : ℕ) : ∀ fuel x : ℕ,
    dropsBelow target fuel x = true → ∃ i : ℕ, collatzStep^[i] x < target
  | 0, x, h => by
    simp only [dropsBelow, Nat.blt_eq] at h
    exact ⟨0, h⟩
  | fuel + 1, x, h => by
    simp only [dropsBelow] at h
    cases hx : Nat.blt x target
    · simp only [hx, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨i, hi⟩ := dropsBelow_sound target fuel (cstep x) h
      refine ⟨i + 1, ?_⟩
      rw [Function.iterate_succ_apply, ← cstep_eq]
      exact hi
    · exact ⟨0, Nat.blt_eq.mp hx⟩

def checkBlock (f : ℕ → Bool) : ℕ → ℕ → Bool
  | lo, 0 => f lo
  | lo, d + 1 => checkBlock f lo d && checkBlock f (lo + 2 ^ d) d

lemma checkBlock_sound {f : ℕ → Bool} : ∀ d lo q : ℕ,
    checkBlock f lo d = true → lo ≤ q → q < lo + 2 ^ d → f q = true
  | 0, lo, q, h, h1, h2 => by
    have hq : q = lo := by omega
    simpa [checkBlock, hq] using h
  | d + 1, lo, q, h, h1, h2 => by
    simp only [checkBlock, Bool.and_eq_true] at h
    by_cases hlt : q < lo + 2 ^ d
    · exact checkBlock_sound d lo q h.1 h1 hlt
    · exact checkBlock_sound d (lo + 2 ^ d) q h.2 (by omega) (by rw [pow_succ'] at h2; omega)

def checkN (n : ℕ) : Bool :=
  if Nat.blt n 1200000 || Nat.ble 1510000 n then true else dropsBelow n 400 n

set_option maxHeartbeats 0 in
lemma checkAll_ok : checkBlock checkN 1200000 19 = true := by decide +kernel

end OMAProofStep3

open OMAProofStep3 in
theorem OMA.solution : OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R1_H3_R3_H3_R1_H2_R1_H3_R1.H3 := by
  intro n hlo hhi _
  have hr : checkN n = true :=
    checkBlock_sound 19 1200000 n checkAll_ok hlo (by omega)
  have h1 : Nat.blt n 1200000 = false := by
    cases hc : Nat.blt n 1200000
    · rfl
    · have := Nat.blt_eq.mp hc; omega
  have h2 : Nat.ble 1510000 n = false := by
    cases hc : Nat.ble 1510000 n
    · rfl
    · have := Nat.ble_eq.mp hc; omega
  simp only [checkN, h1, h2, Bool.false_or, Bool.false_eq_true, ↓reduceIte] at hr
  exact dropsBelow_sound n 400 n hr
