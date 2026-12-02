import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The conjectural lower limiting Linnik exponent for powers of a fixed prime

Source: https://mathoverflow.net/questions/419970/primes-in-arithmetic-progressions-weak-version-of-linniks-theorem-with-prime-p
The conjectural value K(p)=1 is stated in the question. We express its
upper-bound direction directly via the arbitrarily-large-exponent formulation;
the reverse bound follows already from q ≡ 1 (mod p^j) and q prime.
-/

namespace OMA.S_mo_419970_Liminf

/-- For fixed prime p, there are arbitrarily large j with a prime
q congruent to 1 modulo p^j and q < (p^j)^(1+ε). -/
theorem main :
∀ (p : ℕ) (_hp : p.Prime) (ε : ℝ) (_hε : 0 < ε) (J : ℕ),
    ∃ j q : ℕ, J < j ∧ q.Prime ∧ q % p ^ j = 1 ∧
      (q : ℝ) < Real.rpow ((p : ℝ) ^ j) (1 + ε) := by
  sorry

end OMA.S_mo_419970_Liminf
