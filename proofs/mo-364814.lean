import OMAStatements.S_mo_364814

open Function Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_364814.main := by
  intro c p
  let d (q : Polynomial (Polynomial ℂ)) := C c * derivative q
  have h (n : ℕ) : d^[n] p = C c ^ n * derivative^[n] p := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [iterate_succ_apply', iterate_succ_apply', ih, pow_succ']
      simp [d, ← map_pow, derivative_mul, mul_assoc]
  refine ⟨p.natDegree + 1, ?_⟩
  change d^[p.natDegree + 1] p = 0
  rw [h, iterate_derivative_eq_zero (Nat.lt_succ_self _), mul_zero]
