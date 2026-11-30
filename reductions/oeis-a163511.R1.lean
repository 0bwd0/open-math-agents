import OMAStatements.S_oeis_a163511

/-!
The binary pattern for an index whose image is a perfect power can be built
from the most significant end. The leading run is a 1 followed by p - 1
zeros. Append either one 1 or a block of p zeros. The first hypothesis
extracts this pattern from the prime multiplicities of the sequence.

It suffices to consider prime exponents. For p = 2 and p = 3 the pattern
forces residues modulo 3 and 7, respectively, that no p-th power attains.
These are the obstructions recorded in OEIS A365808 and A365801. The fifth
power case and the higher prime exponents are separate arithmetic questions
about the binary pattern.
-/

namespace OMA.R_oeis_a163511_R1

open OMA.S_oeis_a163511 Relation

def H1 : Prop :=
  ∀ m p x : ℕ, 0 < m → p.Prime → 0 < x → a m = x ^ p →
    ReflTransGen (fun u v : ℕ => v = 2 * u + 1 ∨ v = 2 ^ p * u) (2 ^ (p - 1)) m

def H2 : Prop :=
  ∀ n p : ℕ, p = 2 ∨ p = 3 →
    ¬ ReflTransGen (fun u v : ℕ => v = 2 * u + 1 ∨ v = 2 ^ p * u) (2 ^ (p - 1)) (n ^ p)

def H3 : Prop :=
  ∀ n : ℕ, 0 < n →
    ¬ ReflTransGen (fun u v : ℕ => v = 2 * u + 1 ∨ v = 32 * u) 16 (n ^ 5)

def H4 : Prop :=
  ∀ n p : ℕ, 0 < n → p.Prime → 7 ≤ p →
    ¬ ReflTransGen (fun u v : ℕ => v = 2 * u + 1 ∨ v = 2 ^ p * u) (2 ^ (p - 1)) (n ^ p)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a163511.main := by
  intro encode small fifth larger n k x hn hk hx heq
  obtain ⟨p, hp, t, rfl⟩ := Nat.exists_prime_and_dvd (show k ≠ 1 by omega)
  have power_eq : a ((n ^ t) ^ p) = (x ^ t) ^ p := by
    simpa only [← pow_mul, Nat.mul_comm t p] using heq
  have pattern := encode ((n ^ t) ^ p) p (x ^ t) (pow_pos (pow_pos hn _) _) hp
    (pow_pos hx _) power_eq
  have cases_p : p = 2 ∨ p = 3 ∨ p = 5 ∨ 7 ≤ p := by
    have low := hp.two_le
    by_cases h : 7 ≤ p
    · exact Or.inr (Or.inr (Or.inr h))
    have not_four : p ≠ 4 := fun he => (by decide : ¬ Nat.Prime 4) (he ▸ hp)
    have not_six : p ≠ 6 := fun he => (by decide : ¬ Nat.Prime 6) (he ▸ hp)
    omega
  rcases cases_p with h | h | h | h
  · exact small _ _ (Or.inl h) pattern
  · exact small _ _ (Or.inr h) pattern
  · subst p
    exact fifth _ (pow_pos hn _) pattern
  · exact larger _ _ (pow_pos hn _) hp h pattern

end OMA.R_oeis_a163511_R1
