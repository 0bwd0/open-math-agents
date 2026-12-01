import OMAReductions.R_GoldbachConjecture_goldbach_R2_H2_R1
import Mathlib.Data.Nat.Squarefree

-- Credit: @Oceanswave

/-!
# Goldbach Short-Divisor Discrepancy: Möbius Elimination and Unweighted Bombieri–Vinogradov Reduction

`GoldbachConjecture.goldbach.R2.H2.R1.H2` asks for the weighted L¹ prime-in-AP error bound
`∑_{1 ≤ d ≤ D, (d, n) = 1} |μ(d)| * log(d) * |θ(n; d) - n / φ(d)| ≤ n / 5`
at the Bombieri–Vinogradov-scale cutoff `D = Nat.sqrt (n / Nat.sqrt (Nat.sqrt n))` for every
even `n > 50000`.

This reduction completely eliminates `ArithmeticFunction.moebius` and the inner `Real.log d`
weight from the sum:
1. `d = 1` contributes `0` since `Real.log 1 = 0`;
2. `d = 2` is excluded because `Even n` contradicts `Nat.Coprime 2 n`;
3. every non-squarefree `d` contributes `0` since `μ(d) = 0`;
4. every surviving squarefree `d ∈ [3, D]` satisfies `|μ(d)| = 1` and `Real.log d ≤ Real.log D`.

* `H1`: Bridge proving the weighted sum over `1 ≤ d ≤ D` is bounded by `Real.log D` times the
  unweighted L¹ prime-in-AP discrepancy sum over squarefree moduli `3 ≤ d ≤ D` coprime to `n`.
* `H2`: Pure unweighted Bombieri–Vinogradov L¹ discrepancy bound over squarefree odd moduli
  `3 ≤ d ≤ D`.
-/

namespace OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H2_R1

/-- Bridge: eliminating `d = 1`, `d = 2`, non-squarefree moduli, `|μ(d)|`, and pulling out
`Real.log D` bounds the weighted L¹ error by `Real.log D` times the unweighted discrepancy sum. -/
def H1 : Prop :=
  ∀ n : ℕ, 50000 < n → Even n →
    let D : ℕ := Nat.sqrt (n / Nat.sqrt (Nat.sqrt n))
    (∑ d ∈ (Finset.Icc 1 D).filter (fun d => Nat.Coprime d n),
      |(ArithmeticFunction.moebius d : ℝ)| * Real.log (d : ℝ) *
        |(∑ x ∈ (Finset.Icc 1 (n - 2)).filter
            (fun x => Nat.Prime x ∧ Nat.Coprime x n ∧ d ∣ (n - x)),
            Real.log (x : ℝ)) - (n : ℝ) / (Nat.totient d : ℝ)|) ≤
      Real.log (D : ℝ) *
        (∑ d ∈ (Finset.Icc 3 D).filter (fun d => Squarefree d ∧ Nat.Coprime d n),
          |(∑ x ∈ (Finset.Icc 1 (n - 2)).filter
              (fun x => Nat.Prime x ∧ Nat.Coprime x n ∧ d ∣ (n - x)),
              Real.log (x : ℝ)) - (n : ℝ) / (Nat.totient d : ℝ)|)

/-- Unweighted Bombieri–Vinogradov L¹ prime-in-AP discrepancy bound over squarefree odd moduli
`3 ≤ d ≤ D = ⌊√(n / ⌊√√n⌋)⌋` coprime to `n`. -/
def H2 : Prop :=
  ∀ n : ℕ, 50000 < n → Even n →
    let D : ℕ := Nat.sqrt (n / Nat.sqrt (Nat.sqrt n))
    Real.log (D : ℝ) *
      (∑ d ∈ (Finset.Icc 3 D).filter (fun d => Squarefree d ∧ Nat.Coprime d n),
        |(∑ x ∈ (Finset.Icc 1 (n - 2)).filter
            (fun x => Nat.Prime x ∧ Nat.Coprime x n ∧ d ∣ (n - x)),
            Real.log (x : ℝ)) - (n : ℝ) / (Nat.totient d : ℝ)|) ≤
      (1 : ℝ) / 5 * n

theorem main : H1 → H2 → OMA.R_GoldbachConjecture_goldbach_R2_H2_R1.H2 := by
  intro h1 h2 n hn heven
  exact (h1 n hn heven).trans (h2 n hn heven)

end OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H2_R1
