import OMAReductions.R_oeis_a282410_R1_H1_R1
import Mathlib

/-! `C(2m - 1, m - 1)` is half the central binomial coefficient `C(2m, m)`, and
`(m + 1) C(2m + 2, m + 1) = 2 (2m + 1) C(2m, m)`. The kernel walks `m = 5, …, 1000` along this
recurrence and checks `C(2m - 1, m - 1) mod m ^ 5 ≠ 1` at every step, for all `m` in the range,
prime or not. -/

/-- `C(2m - 1, m - 1)` is half of `C(2m, m)`. -/
theorem a282410_half (m : ℕ) (hm : 1 ≤ m) :
    Nat.choose (2 * m - 1) (m - 1) * 2 = Nat.centralBinom m := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  have h1 : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
  rw [h1, Nat.add_sub_cancel, Nat.centralBinom_eq_two_mul_choose,
    show 2 * (k + 1) = 2 * k + 1 + 1 by ring, Nat.choose_succ_succ, Nat.choose_symm_half]
  ring

theorem a282410_next (m : ℕ) :
    2 * (2 * m + 1) * Nat.centralBinom m / (m + 1) = Nat.centralBinom (m + 1) := by
  rw [← Nat.succ_mul_centralBinom_succ]
  exact Nat.mul_div_cancel_left _ (Nat.succ_pos m)

/-- Walk `k` steps from `m`, with `c = C(2m, m)`, checking `(c / 2) mod m ^ 5 ≠ 1`. -/
def a282410_run : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | k + 1, m, c => (c / 2 % m ^ 5 != 1) && a282410_run k (m + 1) (2 * (2 * m + 1) * c / (m + 1))

theorem a282410_run_sound : ∀ k m, a282410_run k m (Nat.centralBinom m) = true →
    ∀ j, m ≤ j → j < m + k → Nat.centralBinom j / 2 % j ^ 5 ≠ 1 := by
  intro k
  induction k with
  | zero => intro m _ j h1 h2; omega
  | succ k ih =>
    intro m h j h1 h2
    simp only [a282410_run, a282410_next, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
    by_cases hj : j = m
    · subst hj
      exact h.1
    · exact ih (m + 1) h.2 j (by omega) (by omega)

theorem a282410_run_ok : a282410_run 996 5 (Nat.centralBinom 5) = true := by decide +kernel

theorem OMA.solution : OMA.R_oeis_a282410_R1_H1_R1.H2 := by
  intro p _ h5 h1000
  have h := a282410_run_sound 996 5 a282410_run_ok p h5 (by omega)
  rwa [← a282410_half p (by omega), Nat.mul_div_cancel _ (by norm_num : 0 < 2)] at h
