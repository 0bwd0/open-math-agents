import OMAStatements.S_oeis_a389364
import Mathlib.Logic.Function.Iterate

/-! A digit-sum division by ten can be removed anywhere along a chain.
This leaves only chains avoiding such a division to classify, and two explicit
numbers to verify. Source: https://oeis.org/A389364. -/

namespace OMA.R_oeis_a389364_R1

open OMA.S_oeis_a389364

def H1 : Prop := ∀ k n : ℕ, Chain (k + 1) n →
  (∃ i < k + 1, digitSum ((fun t => t / digitSum t)^[i] n) = 10) →
    ∃ m, n = 10 * m ∧ Chain k m

def H2 : Prop := ∀ k n : ℕ, 0 < k → Chain k n →
  (Nat.digits 10 n).length = k + 2 → 9723402 ≤ n →
  (∀ i < k, digitSum ((fun t => t / digitSum t)^[i] n) ≠ 10) →
    n = 9723402 ∨ n = 74401740

def H3 : Prop := NewTerm 9723402 ∧ NewTerm 74401740

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a389364.main := by
  intro peel classify endpoints n hn
  constructor
  · intro hnew
    obtain ⟨⟨k, hk, hc, hl⟩, hprimitive⟩ := hnew
    apply classify k n hk hc hl hn
    intro i hi hs
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
    obtain ⟨m, hm, hmchain⟩ := peel j n hc ⟨i, hi, hs⟩
    have hmpos : 0 < m := by omega
    have hj : 0 < j := by
      by_contra! hz
      obtain rfl : j = 0 := by omega
      cases hmchain with
      | stop hr => have hsmall := hr.2.1; omega
    apply hprimitive
    refine ⟨m, 1, by omega, ⟨j, hj, hmchain, ?_⟩, by decide, by simpa using hm⟩
    rw [hm, Nat.digits_base_mul (by decide : 1 < 10) hmpos] at hl
    simp only [List.length_cons] at hl
    omega
  · rintro (rfl | rfl)
    · exact endpoints.1
    · exact endpoints.2

end OMA.R_oeis_a389364_R1
