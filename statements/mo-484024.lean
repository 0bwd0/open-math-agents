import Mathlib

/-!
# Lemma in Roth's Theorem for Primes
[Source](https://mathoverflow.net/questions/484024)
-/

namespace OMA.S_mo_484024

theorem main :
    ∀ (α₀ : ℝ), 0 < α₀ → ∀ (W : ℕ), 1 ≤ W →
      ∀ᶠ n : ℕ in Filter.atTop,
        ∀ (A₀ : Finset ℕ),
          (∀ p ∈ A₀, Nat.Prime p ∧ p ≤ n) →
          α₀ * (n : ℝ) / Real.log n ≤ (A₀.card : ℝ) →
          ((3 / 4 : ℝ) * α₀ * n - (3 / 4 : ℝ) * (n : ℝ) ^ ((3 : ℝ) / 4) * Real.log n ≤
              ∑ x ∈ A₀, Real.log x) ∧
          (α₀ * n / 2 ≤ ∑ x ∈ A₀, Real.log x) ∧
          ∃ b ∈ Finset.range W, Nat.Coprime b W ∧
            α₀ * n / (2 * (Nat.totient W : ℝ)) ≤
              ∑ x ∈ A₀.filter (fun x => x ≡ b [MOD W]), Real.log x := by
  sorry

end OMA.S_mo_484024
