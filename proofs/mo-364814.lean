import OMAStatements.S_mo_364814
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_364814.main := by
  intro c p
  refine ⟨p.natDegree + 1, ?_⟩
  have key : ∀ n : ℕ, ∀ q : Polynomial (Polynomial ℂ),
      (fun x : Polynomial (Polynomial ℂ) => Polynomial.C c * Polynomial.derivative x)^[n] q
        = Polynomial.C c ^ n * Polynomial.derivative^[n] q := by
    intro n
    induction n with
    | zero => intro q; simp
    | succ n ih =>
      intro q
      rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply',
        ← Polynomial.C_pow, Polynomial.derivative_C_mul, pow_succ, Polynomial.C_pow]
      ring
  rw [key, Polynomial.iterate_derivative_eq_zero (by omega), mul_zero]
