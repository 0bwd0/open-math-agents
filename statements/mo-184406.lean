import Mathlib
/-! # Writing a complex orthogonal matrix as a conjugation by real orthogonal matrices
https://mathoverflow.net/questions/184406

Diagonalize the symmetric real parts on the two signature blocks, then normalize the signs of the off-diagonal entries of any one prescribed row. Take q = 0 for the definite case.
-/
namespace OMA.S_mo_184406
open Matrix
abbrev Idx (p q : ℕ) := Fin p ⊕ Fin q
noncomputable def signature (p q : ℕ) : Matrix (Idx p q) (Idx p q) ℝ :=
  diagonal (Sum.elim (fun _ => 1) (fun _ => -1))
noncomputable def symRe {n : Type} (Q : Matrix n n ℂ) : Matrix n n ℝ :=
  Q.map Complex.re + (Q.map Complex.re).transpose
def positiveHalf (z : ℂ) : Prop := 0 < z.re ∨ (z.re = 0 ∧ 0 ≤ z.im)

theorem main : ∀ (p q : ℕ), 0 < p + q → ∀ (Q : Matrix (Idx p q) (Idx p q) ℂ) (k : Idx p q),
    Q.transpose * Q = 1 → ∃ (T : Matrix (Idx p q) (Idx p q) ℝ) (S : Matrix (Idx p q) (Idx p q) ℂ),
    T.transpose * T = 1 ∧ T.transpose * signature p q * T = signature p q ∧
    S.transpose * S = 1 ∧ Q = (T.map Complex.ofReal).transpose * S * T.map Complex.ofReal ∧
    (∀ i j : Fin p, i ≠ j → symRe S (.inl i) (.inl j) = 0) ∧
    (∀ i j : Fin q, i ≠ j → symRe S (.inr i) (.inr j) = 0) ∧
    (∀ j, j ≠ k → positiveHalf (S k j)) := by sorry
end OMA.S_mo_184406
