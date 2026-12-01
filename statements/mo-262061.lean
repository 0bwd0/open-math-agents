import Mathlib

/-! # p-adic analogue of self-adjoint operator
https://mathoverflow.net/questions/262061 -/

namespace OMA.S_mo_262061

open Matrix

theorem main : ∀ (p : ℕ) [Fact p.Prime] (n : ℕ), 0 < n →
    ∀ (A : Matrix (Fin n) (Fin n) ℚ_[p]), A.transpose = A →
    ∀ (d : Fin n → ℚ_[p]), Function.Injective d →
    (∀ i, ∃ (v : Fin n → ℚ_[p]) (c : ℚ_[p]),
      A.mulVec v = d i • v ∧ c ≠ 0 ∧ dotProduct v v = c ^ 2) →
    ∃ U : Matrix (Fin n) (Fin n) ℚ_[p],
      U.transpose * U = 1 ∧ U * U.transpose = 1 ∧ A = U * diagonal d * U.transpose := by sorry

end OMA.S_mo_262061
