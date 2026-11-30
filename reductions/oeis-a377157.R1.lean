import OMAStatements.S_oeis_a377157

-- Reduction oeis-a377157.R1 of A377157: a(n) = n for n <= 3; for n > 3, a(n) is the smallest unused positive number that is coprime to a(n-1) if a(n-1) is prime and copri
-- Credit: @perturbedmuffin
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# oeis-a377157: injectivity, and the open surjectivity

`Set.BijOn a (Set.Ici 1) (Set.Ici 1)` splits into `MapsTo ∧ InjOn` and `SurjOn`.

* `H1` (provable): `a` maps `n ≥ 1` to positive values injectively. Every candidate set is nonempty: with `u, v` the
  two newest terms (both `≥ 2`, since `1` is used at the start) and `S` the sum of the terms so far,
  `u * v * (S + 1) + 1` is new and admissible when `u` or `v` is prime, and `u * v * (S + 1)` otherwise. So each
  next term is positive, new and admissible, and the term list stays duplicate-free.
* `H2` (open): every positive integer occurs. It would follow from infinitely many prime terms: once all values
  below a missing `m` have occurred, a prime term `> m` followed by a term `> m` makes `m` the next term.

`main` combines them.
-/

namespace OMA.R_oeis_a377157_R1

/-- `a` maps `n ≥ 1` to positive values, injectively. -/
def H1 : Prop :=
  Set.MapsTo OMA.S_oeis_a377157.a (Set.Ici 1) (Set.Ici 1) ∧ Set.InjOn OMA.S_oeis_a377157.a (Set.Ici 1)

/-- Every positive integer occurs. -/
def H2 : Prop := Set.SurjOn OMA.S_oeis_a377157.a (Set.Ici 1) (Set.Ici 1)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a377157.main := by
  intro h1 h2
  exact ⟨h1.1, h1.2, h2⟩

end OMA.R_oeis_a377157_R1
