import OMAStatements.S_oeis_a258139

-- Reduction oeis-a258139.R1 of A258139: Number of ways to write n as p^2 + q with p and q both prime.
-- Credit: @stoyanov-x
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a258139_R1

/-- Every positive shift window of length six contains `p^2 + q`. -/
def H1 : Prop :=
  ∀ n : ℕ, 0 < n →
    ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = n + r

/-- The exact exceptional set for the arithmetic progression `6 * k + 2`. -/
def H2 : Prop :=
  ∀ k : ℕ,
    (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ^ 2 + q = 6 * k + 2) ↔
      k ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a258139.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a258139_R1
