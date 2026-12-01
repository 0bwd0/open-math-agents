import Mathlib

/-! # Simultaneously using the real and 2-adic norms
https://mathoverflow.net/questions/202645

The rational product formula identifies the underlying principle; retaining only the real and binary factors gives a lower bound on nonzero integers.
-/
namespace OMA.S_mo_202645

theorem main :
    (∀ x : ℚ, x ≠ 0 → |x| * (∏ᶠ p : Nat.Primes, padicNorm p.val x) = 1) ∧
    (∀ x : ℤ, x ≠ 0 → 1 ≤ |(x : ℚ)| * padicNorm 2 x) := by sorry

end OMA.S_mo_202645
