import Mathlib
/-! # Which sums-of-two-squares are totients?
https://mathoverflow.net/questions/371240
-/
namespace OMA.S_mo_371240

def A : Set ℕ := {n | ∃ x y : ℤ, (n : ℤ) = x^2 + y^2}
def B : Set ℕ := {n | ∃ m : ℕ, 0 < m ∧ n = m.totient}

theorem main : ∀ n : ℕ, 0 < n → (n ∈ A ∩ B ↔
  (∀ q ∈ n.primeFactors, q % 4 = 3 → Even (padicValNat q n)) ∧
  ∃ s : Finset ℕ, (∀ p ∈ s, p.Prime ∧ p - 1 ∣ n) ∧
    (∏ p ∈ s, (p - 1)) ∣ n ∧ (n / (∏ p ∈ s, (p - 1))).primeFactors ⊆ s) := by sorry
end OMA.S_mo_371240
