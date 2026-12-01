import Mathlib
/-!
# Paths between prime ideals with a common generalization
For the question about paths between maximal ideals, any two prime
ideals containing a common prime are joined by a path through that
prime. In particular every two primes of an integral domain are joined
through the zero ideal, so this answers the question for domains.
Source: https://mathoverflow.net/questions/379341
Formalization: AI-generated with Codex, submitted by @Genbox.
-/
namespace OMA.S_mo_379341

theorem main :
  (∀ (R : Type) [CommRing R] (p q r : PrimeSpectrum R),
    r ≤ p → r ≤ q → Joined p q) ∧
  (∀ (R : Type) [CommRing R] [IsDomain R] (p q : PrimeSpectrum R), Joined p q) := by sorry
end OMA.S_mo_379341