import Mathlib
/-! # Representation of a matrix ring
Source: https://mathoverflow.net/questions/300238
-/
namespace OMA.S_mo_300238
/-- Integer powers in a monoid, with negative exponents defined only for units. -/
def IPow {M : Type*} [Monoid M] (A : M) : ℤ → M → Prop
  | .ofNat k, B => B = A ^ k
  | .negSucc k, B => ∃ u : Mˣ, (u : M) = A ∧ B = ↑(u⁻¹ ^ (k+1))

def Word {M : Type*} [Monoid M] (S T X : M) : Prop :=
  ∃ (a b c : ℤ) (A B C : M), IPow S a A ∧ IPow T b B ∧ IPow S c C ∧
    (X = A*B*C ∨ ∃ (d e : ℤ) (D E : M), IPow T d D ∧ IPow S e E ∧ X = A*B*C*D*E)

theorem main : ∀ (p q n : ℕ), p.Prime → q.Prime → p ≠ q → 0 < n →
  ∃ S T : Matrix (Fin n) (Fin n) (ZMod (p*q)), ∀ X, Word S T X := by sorry
end OMA.S_mo_300238
