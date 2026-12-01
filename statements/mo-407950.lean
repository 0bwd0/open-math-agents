import Mathlib

/-! # Size of 3-SAT assignments
https://mathoverflow.net/questions/407950

Clauses are triples of signed variables (repetitions allowed). Conjunctions are
finite sets since clause order and multiplicity do not affect truth sets.
For positive variable count a tautology allows padding to a common length,
so counting all truth sets gives the maximum over clause counts.
-/
namespace OMA.S_mo_407950
abbrev Lit (n : ℕ) := Fin n × Bool
abbrev Clause (n : ℕ) := Lit n × Lit n × Lit n
def Holds {n : ℕ} (a : Fin n → Bool) (c : Clause n) : Prop :=
  a c.1.1 = c.1.2 ∨ a c.2.1.1 = c.2.1.2 ∨ a c.2.2.1 = c.2.2.2
noncomputable def models {n : ℕ} (f : Finset (Clause n)) : Set (Fin n → Bool) :=
  {a | ∀ c ∈ f, Holds a c}
noncomputable def W (n : ℕ) : ℕ := by
  classical
  exact (Finset.univ.image (@models n)).card

theorem main : ∀ n : ℕ, 3 ≤ n →
    2 ^ ((n / 3) ^ 3) ≤ W n ∧ W n ≤ 2 ^ ((2 * n) ^ 3) := by sorry
end OMA.S_mo_407950
