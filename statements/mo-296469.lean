import Mathlib
/-! # Reduction of an elementary decomposition of an Iwasawa module
https://mathoverflow.net/questions/296469
-/
namespace OMA.S_mo_296469
open Polynomial Matrix
/-- The elementary model, in the power bases of the cyclic summands.  A block for
`g = f^e` describes multiplication by T modulo the monic polynomial g. -/
def Elementary {p n : ℕ} [Fact p.Prime] (B : Matrix (Fin n) (Fin n) ℤ_[p]) : Prop :=
  ∃ (k : ℕ) (f : Fin k → Polynomial ℤ_[p]) (e : Fin k → ℕ),
    (∀ i, (f i).Monic ∧ Irreducible (f i) ∧ 0 < (f i).natDegree ∧ 0 < e i ∧
      ∀ j < (f i).natDegree, (p : ℤ_[p]) ∣ (f i).coeff j) ∧
    ∃ s : Fin n ≃ Σ i : Fin k, Fin ((f i ^ e i).natDegree), ∀ a b,
      B a b = if (s a).1 = (s b).1 then
        (if (s b).2.val + 1 = (f (s b).1 ^ e (s b).1).natDegree then
          -(f (s b).1 ^ e (s b).1).coeff (s a).2.val
        else if (s a).2.val = (s b).2.val + 1 then 1 else 0) else 0
/-- Nonzero determinant for an intertwiner between full p-adic lattices says
that its kernel and cokernel are finite.  Isomorphism after reduction is
similarity of the reduced T-actions, not invertibility of the given map. -/
theorem main : ∀ (p n : ℕ) [Fact p.Prime], 0 < n →
    ∀ A B : Matrix (Fin n) (Fin n) ℤ_[p], A.det ≠ 0 →
    IsNilpotent (A.map PadicInt.toZMod) → Elementary B →
    (∃ P : Matrix (Fin n) (Fin n) ℤ_[p], P.det ≠ 0 ∧ P * A = B * P) →
    ∃ U : Matrix (Fin n) (Fin n) (ZMod p), U.det ≠ 0 ∧
      U * A.map PadicInt.toZMod = B.map PadicInt.toZMod * U := by sorry
end OMA.S_mo_296469
