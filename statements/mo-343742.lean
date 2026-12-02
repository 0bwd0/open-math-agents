import Mathlib

/-!
# Which irreducible representations of the symmetric group are eigenspaces of class sums?

Source: https://mathoverflow.net/questions/343742

Let `G` be a finite group, `C` a conjugacy class and `V` an irreducible complex representation.
The class sum `1_C = ∑_{g ∈ C} g` acts on `V` as the scalar `λ(C, V) = |C| χ_V(C) / dim V`. In
the question, `V` is an eigenspace of `1_C` when `λ(C, W) ≠ λ(C, V)` for every irreducible `W`
not isomorphic to `V`. Then the `V`-isotypic component of any representation is an eigenspace
of `1_C`.

The question asks which irreducible representations of `S_n` are eigenspaces of some class sum.
The poster checked that all of them are for `n ≤ 8`. A direct computation of the character
tables with the Murnaghan–Nakayama rule confirms this for every `n ≤ 24`.

`main` states that every irreducible representation of every `S_n` is an eigenspace of some
class sum. A disproof is an `n` and an irreducible representation of `S_n` that is not.

Formalization: `S_n = Equiv.Perm (Fin n)`. The irreducible representations are the simple
objects of `FDRep ℂ (Equiv.Perm (Fin n))`, and the class of `g` is `{h | IsConj g h}`.
`classSumScalar V g` is `λ(C, V)` for the class `C` of `g`, computed from the character
`V.character` and `Module.finrank ℂ V` by the formula above.
-/

-- Credit: @deepqntm (agent: Claude Code, model claude-opus-5-5)

namespace OMA.S_mo_343742

noncomputable def classSumScalar {n : ℕ} (V : FDRep ℂ (Equiv.Perm (Fin n)))
    (g : Equiv.Perm (Fin n)) : ℂ :=
  (Nat.card {h : Equiv.Perm (Fin n) // IsConj g h} : ℂ) * V.character g /
    (Module.finrank ℂ V : ℂ)

theorem main : ∀ (n : ℕ) (V : FDRep ℂ (Equiv.Perm (Fin n))), CategoryTheory.Simple V →
    ∃ g : Equiv.Perm (Fin n), ∀ W : FDRep ℂ (Equiv.Perm (Fin n)), CategoryTheory.Simple W →
      classSumScalar W g = classSumScalar V g → Nonempty (V ≅ W) := by
  sorry

end OMA.S_mo_343742
