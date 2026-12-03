import OMAReductions.R_oeis_a378125_R1

open OMA.S_oeis_a378125

theorem OMA.solution : OMA.R_oeis_a378125_R1.H1 := by
  intro m hm
  have h0 : (m : ℚ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
  have disc : (curve m).Δ = (m : ℚ) ^ 2 * (m * ((m + 2 : ℚ) ^ 2 + 19) + 9) := by
    simp [curve, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈]
    ring
  rw [disc]
  apply mul_ne_zero (pow_ne_zero 2 h0)
  rcases hm with h | h
  · have hm0 : (0 : ℚ) < m := by exact_mod_cast h
    positivity
  · have hm0 : (m : ℚ) ≤ -2 := by exact_mod_cast (show m ≤ -2 by omega)
    have hprod := mul_nonpos_of_nonpos_of_nonneg (show (m : ℚ) + 2 ≤ 0 by linarith)
      (sq_nonneg ((m : ℚ) + 2))
    apply ne_of_lt
    nlinarith [sq_nonneg ((m : ℚ) + 2)]
