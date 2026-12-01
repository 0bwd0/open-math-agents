import Mathlib

namespace OMA.S_mo_411871

/-- https://mathoverflow.net/questions/411871
A polynomial trajectory meets finitely many non-contained hyperplanes only
at finitely many times: each hyperplane equation pulls back to a polynomial
in time, and nonzero polynomials have finitely many roots. The statement
formalizes this root-finiteness step for any finite family; hyperplanes
containing the whole trajectory are explicitly excluded. -/
theorem main : ∀ (k : ℕ) (p : Fin k → Polynomial ℝ),
    Set.Finite {t : ℝ | ∃ j, p j ≠ 0 ∧ (p j).eval t = 0} := by
  sorry

end OMA.S_mo_411871
