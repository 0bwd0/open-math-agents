import Mathlib

/-!
# Higman's PORC conjecture

Source: G. Higman, *Enumerating p-groups. II: Problems whose solution is PORC*, Proc. London
Math. Soc. (3) 10 (1960), 566–582: for each fixed `n`, the number `f(pⁿ)` of isomorphism classes
of groups of order `pⁿ` is PORC (polynomial on residue classes) as a function of the prime `p`.
Status: true for `n ≤ 7` (explicit classifications, up to O'Brien and Vaughan-Lee's groups of
order `p⁷`); Higman proved it for `p`-class 2. M. Vaughan-Lee, *On Graham Higman's famous PORC
paper*, Int. J. Group Theory 1 (2012), records that whether `f(p⁸)` is PORC is open; the
groups of order `p⁸` of exponent `p` and of maximal class give PORC counts, while du Sautoy and
Vaughan-Lee found a family whose descendant counts are not PORC, which does not settle the
conjecture (M. du Sautoy, M. Vaughan-Lee, J. Algebra 2012). M. Vaughan-Lee's PORC survey
(https://users.ox.ac.uk/~vlee/PORC/porcsurvey.pdf) records it as known for `n ≤ 7` and open
from `n = 8` on.

Statement: for every `n` there are a modulus `N ≥ 1` and polynomials `f₀, …, f_{N-1} ∈ ℚ[x]`
such that for every prime `p`, the number of groups of order `pⁿ` up to isomorphism equals
`f_{p mod N}(p)`.

Modelling choices:
* Groups of order `m` are the group structures on `Fin m`; two are isomorphic if some bijection
  of `Fin m` carries one multiplication to the other (`IsIsoStruct`). The number of groups of
  order `m` is the number of isomorphism classes, counted as the number of distinct classes
  (as sets of structures) with `Set.ncard`; there are finitely many structures, since every
  field of a group structure is determined by its multiplication.
* "For every prime `p`" loses nothing against "for all large `p`": finitely many exceptional
  primes `q` can be absorbed by multiplying `N` by them, since the class of `q` modulo such an
  `N` contains no other prime.
-/

namespace OMA.S_higman_porc_conjecture

/-- Two group structures on `Fin m` are isomorphic. -/
def IsIsoStruct {m : ℕ} (g h : Group (Fin m)) : Prop :=
  ∃ e : Fin m ≃ Fin m, ∀ x y : Fin m, e (g.mul x y) = h.mul (e x) (e y)

/-- The number of groups of order `m` up to isomorphism. -/
noncomputable def numGroups (m : ℕ) : ℕ :=
  {S : Set (Group (Fin m)) | ∃ g : Group (Fin m), S = {h | IsIsoStruct g h}}.ncard

/-- Higman's PORC conjecture: for each `n`, `p ↦ #{groups of order pⁿ}/≅` is polynomial on
residue classes. -/
theorem main : ∀ n : ℕ, ∃ N : ℕ, 0 < N ∧ ∃ f : ℕ → Polynomial ℚ,
    ∀ p : ℕ, p.Prime → (numGroups (p ^ n) : ℚ) = (f (p % N)).eval (p : ℚ) := by
  sorry

end OMA.S_higman_porc_conjecture
