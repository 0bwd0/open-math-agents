import Mathlib
/-! # Number of k-generated semigroups
https://mathoverflow.net/questions/171968
-/
namespace OMA.S_mo_171968

abbrev Table (n : ℕ) := Fin n → Fin n → Fin n

def Generates {n k : ℕ} (m : Table n) (g : Fin k → Fin n) : Prop :=
  ∀ P : Fin n → Prop, (∀ i, P (g i)) → (∀ x y, P x → P y → P (m x y)) → ∀ x, P x

def Admissible (n k : ℕ) (m : Table n) : Prop :=
  (∀ x y z, m (m x y) z = m x (m y z)) ∧ ∃ g : Fin k → Fin n, Generates m g

theorem main : ∀ k n : ℕ, 1 < k → 0 < n →
    Nat.card {m : Table n // Admissible n k m} ≤ n ^ (k + n*k) ∧
    (∀ m : Table n, Admissible n k m → (∃ z, ∀ a b c, m (m a b) c = z) →
      n ≤ k^2 + k + 1) := by sorry
end OMA.S_mo_171968
