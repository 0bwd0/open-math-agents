import Mathlib

/-! # How to calculate/approximate expectation of function of a binomial random variable?
https://mathoverflow.net/questions/82118

For `m = 0` the displayed expressions are undefined. The exact finite-sum
calculation is consequently stated with explicit values `a` and `b` at zero,
while the positive-count summands are written out as the expressions asked for. -/
namespace OMA.S_mo_82118
open MeasureTheory

noncomputable def q (r γ : ℝ) (m : ℕ) : ℝ :=
  Real.exp (-((2 : ℝ) ^ (((m : ℝ) + 1) / m * r) - 1) / γ)

noncomputable def firstExtension (a r γ : ℝ) (m : ℕ) : ℝ :=
  if m = 0 then a else (m : ℝ) / (m + 1) * q r γ m

noncomputable def secondExtension (b r γ : ℝ) (m : ℕ) : ℝ :=
  if m = 0 then b else
    (m : ℝ) / (m + 1) * (q r γ m) ^ (m - 1) -
      (m : ℝ) / (m + 1) * (q r γ m) ^ m

noncomputable def weight (p : NNReal) (n m : ℕ) : ℝ :=
  (p : ℝ) ^ m * (1 - (p : ℝ)) ^ (n - m) * n.choose m

noncomputable def firstPositive (r γ : ℝ) (m : ℕ) : ℝ :=
  (m : ℝ) / (m + 1) *
    Real.exp (-((2 : ℝ) ^ (((m : ℝ) + 1) / m * r) - 1) / γ)

noncomputable def secondPositive (r γ : ℝ) (m : ℕ) : ℝ :=
  (m : ℝ) / (m + 1) *
      (Real.exp (-((2 : ℝ) ^ (((m : ℝ) + 1) / m * r) - 1) / γ)) ^ (m - 1) -
    (m : ℝ) / (m + 1) *
      (Real.exp (-((2 : ℝ) ^ (((m : ℝ) + 1) / m * r) - 1) / γ)) ^ m

theorem main : ∀ (n : ℕ) (p : NNReal) (hp : p ≤ 1) (r γ a b : ℝ),
    1 ≤ n → 0 < r → 0 < γ →
    (∫ m : Fin (n + 1), firstExtension a r γ m ∂(PMF.binomial p hp n).toMeasure =
      (1 - (p : ℝ)) ^ n * a +
        ∑ i : Fin n, weight p n (i.val+1) * firstPositive r γ (i.val+1)) ∧
    (∫ m : Fin (n + 1), secondExtension b r γ m ∂(PMF.binomial p hp n).toMeasure =
      (1 - (p : ℝ)) ^ n * b +
        ∑ i : Fin n, weight p n (i.val+1) * secondPositive r γ (i.val+1)) := by sorry
end OMA.S_mo_82118
