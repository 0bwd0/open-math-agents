import Mathlib

/-!
# p-adic Lie theory
[Source](https://mathoverflow.net/questions/123720)

Formalizes the question of whether the p-adic matrix exponential map
surjects onto `GL (Fin n) ℚ_[p]`.
-/

namespace OMA.S_mo_123720

theorem main : ∀ (p : ℕ) [Fact p.Prime] (n : ℕ), 0 < n →
    ∀ g : GL (Fin n) ℚ_[p],
      ∃ A : Matrix (Fin n) (Fin n) ℚ_[p],
        Summable (fun k : ℕ => (k.factorial : ℚ)⁻¹ • A ^ k) ∧
        (∑' k : ℕ, (k.factorial : ℚ)⁻¹ • A ^ k) = (g : Matrix (Fin n) (Fin n) ℚ_[p]) := by
  sorry

end OMA.S_mo_123720
