import OMAStatements.S_mo_42696
import Mathlib

/-!
This is the difference equation of the Bernoulli polynomials, available in Mathlib as
`Polynomial.bernoulli_eval_one_add`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_42696.main := by
  exact fun n x => Polynomial.bernoulli_eval_one_add n x
