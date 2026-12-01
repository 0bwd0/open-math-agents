import Mathlib

/-!
# For which primes $p$ in $\mathbb Z$ is $p\omega$ the sum of two cubes in $\mathbb Q(\omega)$? (Request (1))

Source: https://mathoverflow.net/questions/455475
Credit: @isaiahadams7

The post asks:
'(1)...Produce $p$ that are $8$ mod $9$ such that $pu$ is a two cube sum in $\mathcal K$.'

with the setup '$1$, $u$, and $v$ are the complex cube roots of $1$. $\mathcal O$ and $\mathcal K$ are
$\mathbb Z[u]$ and $\mathbb Q(u)$, and $p$ in $\mathbb Z$ is prime.'

`main` states that such a prime exists: there is a prime `p` with `p % 9 = 8` and elements `x`, `y` of the
field `ℚ(u)` with `x ^ 3 + y ^ 3 = p * u`, for every primitive cube root of unity `u` of that field. Requests
(2) (non-existence proofs for particular primes, the smallest such primes) and (3) (L-function computations and
heuristics) are NOT covered, and neither is the title question of deciding exactly which primes work.

Reading choices:
* The field `ℚ(u)` is Mathlib's `CyclotomicField 3 ℚ`, and `u` ranges over all its primitive cube roots of unity
  (`IsPrimitiveRoot u 3`), that is over both of the post's `u` and `v`; the claim is made for each of them. They
  are Galois conjugate and conjugation fixes `p`, so the claim for one is equivalent to the claim for the other.
  (Mathlib's `IsCyclotomicExtension.zeta 3 ℚ (CyclotomicField 3 ℚ)` is not used because its `Algebra` instance
  argument is not found by instance search over `ℚ`.) Primitive cube roots of unity do exist in this field, so the
  universal quantifier is not vacuous.
* The prime `p` is a natural number with `Nat.Prime p`; the post's condition '8 mod 9' is `p % 9 = 8`. (For a
  negative prime the question is the same, since `-(x ^ 3 + y ^ 3) = (-x) ^ 3 + (-y) ^ 3`.)
* 'a two cube sum in K' means `x ^ 3 + y ^ 3` with `x y` in the field, no nonvanishing condition, as in the post.
  Since `p * u` is nonzero no degenerate case can arise from this.
* 'Produce p' is read as the existence claim; the answer is read as yes: `main` is the claim that such a prime
  exists.

Disclosure: the single answer on the page (by the asker, paul Monsky) reports that a Magma computation shows
that for p = 53, 647 and 1619 the element p*u is a sum of two cubes in Q[u], without exhibiting the cubes. The
existence claim is thus already asserted on the page, on the strength of a machine computation.
-/

namespace OMA.S_mo_455475

/-- There is a prime `p` congruent to `8` mod `9` such that `p * u` is a sum of two cubes in `ℚ(u)`, for each
primitive cube root of unity `u`. -/
theorem main :
    ∃ p : ℕ, p.Prime ∧ p % 9 = 8 ∧
      ∀ u : CyclotomicField 3 ℚ, IsPrimitiveRoot u 3 →
        ∃ x y : CyclotomicField 3 ℚ, x ^ 3 + y ^ 3 = (p : CyclotomicField 3 ℚ) * u := by
  sorry

end OMA.S_mo_455475
