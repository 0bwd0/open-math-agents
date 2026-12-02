import OMAReductions.R_OeisA55487_conjecture_R1_H1_R1_H2_R1
import Mathlib

/-!
Step OeisA55487.conjecture.R1.H1.R1.H2.R1.H1: hypothesis H1 of reduction
OeisA55487.conjecture.R1.H1.R1.H2.R1.

If every `n ≥ 241` with `n! + 1` composite has some `a ≥ 1` with `2a ∣ n!`, `4a² ≤ n!` and both
`2a + 1` and `n!/(2a) + 1` prime, then every `n > 240` that is not a factorial prime (that is,
`n! + 1` is not prime) has a factorization `n! = x * y` with `x + 1` and `y + 1` prime.

Proof. Take `x = 2a` and `y = n!/(2a)`; then `x * y = n!` because `2a ∣ n!`.
-/

theorem OMA.solution : OMA.R_OeisA55487_conjecture_R1_H1_R1_H2_R1.H1 := by
  intro h n hn hnp
  obtain ⟨a, -, hdvd, -, hp1, hp2⟩ := h n (by omega) hnp
  exact ⟨2 * a, n.factorial / (2 * a), (Nat.mul_div_cancel' hdvd).symm, hp1, hp2⟩
