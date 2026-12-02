import OMAReductions.R_WallSunSun_infinite_isWallSunSunPrime_R1_H1_R1
import Mathlib

/-!
Step WallSunSun.infinite_isWallSunSunPrime.R1.H1.R1.H1: hypothesis H1 of reduction
WallSunSun.infinite_isWallSunSunPrime.R1.H1.R1.

If for every bound `B` there are `n ≥ max B 2` and a prime `p > n` with `p ^ 2` dividing
`F (n! / 2)` or `F (n! / 2 - 1) + F (n! / 2 + 1)`, then for every `B` there are `n ≥ B` and a prime
`p > n` with `p ^ 2 ∣ F (n!)`.

Proof. For `n ≥ 2` the factorial is even, `n! = 2 * k` with `k = n! / 2 ≥ 1`. Writing `k = j + 1`,
`F (2 * k) = F k * (2 * F (k + 1) - F k)` (`Nat.fib_two_mul`) and
`2 * F (j + 2) - F (j + 1) = F j + F (j + 2)` (from `F (j + 2) = F j + F (j + 1)`), so
`F (n!) = F k * (F (k - 1) + F (k + 1))`, and `p ^ 2` divides one of the two factors.
-/

theorem OMA.solution : OMA.R_WallSunSun_infinite_isWallSunSunPrime_R1_H1_R1.H1 := by
  intro h B
  obtain ⟨n, hBn, hn2, p, hnp, hp, hdiv⟩ := h B
  refine ⟨n, hBn, p, hnp, hp, ?_⟩
  obtain ⟨k, hk⟩ : 2 ∣ n.factorial := Nat.dvd_factorial (by norm_num) hn2
  have hhalf : n.factorial / 2 = k := by
    rw [hk]
    omega
  rw [hhalf] at hdiv
  have hk1 : 1 ≤ k := by
    have h2 := Nat.self_le_factorial n
    omega
  rw [hk]
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have hsplit : Nat.fib (2 * (j + 1)) =
      Nat.fib (j + 1) * (Nat.fib (j + 1 - 1) + Nat.fib (j + 1 + 1)) := by
    rw [Nat.fib_two_mul]
    have h3 : Nat.fib (j + 1 + 1) = Nat.fib j + Nat.fib (j + 1) := Nat.fib_add_two
    have h4 : j + 1 - 1 = j := by omega
    rw [h4]
    congr 1
    omega
  rw [hsplit]
  rcases hdiv with h1 | h2
  · exact Dvd.dvd.mul_right h1 _
  · exact Dvd.dvd.mul_left h2 _
