import Mathlib

/-!
# Newton Method in the p-adic case
https://mathoverflow.net/questions/85966

For a polynomial over the p-adic integers, one Newton step with unit
derivative takes an approximation modulo p^k to one modulo p^(2k).
-/
namespace OMA.S_mo_85966

theorem main :
    ∀ (p : ℕ) [Fact (Nat.Prime p)] (f : Polynomial (PadicInt p))
      (α x dInv : PadicInt p) (k : ℕ),
      f.eval α = 0 → f.derivative.eval x * dInv = 1 →
      (p : PadicInt p) ^ k ∣ x - α →
      (p : PadicInt p) ^ (2 * k) ∣ (x - f.eval x * dInv) - α := by
  sorry

end OMA.S_mo_85966
