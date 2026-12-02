import OMAStatements.S_mo_468427

open ArithmeticFunction LSeries in
theorem OMA.solution : type_of% @OMA.S_mo_468427.main := by
  intro s hs
  have hs1 : 1 < s.re := by linarith
  have hs2 : 1 < (s - 1).re := by simp; linarith
  set Z : ArithmeticFunction ℂ := ↑(ArithmeticFunction.zeta : ArithmeticFunction ℕ) with hZ
  set P : ArithmeticFunction ℂ := ↑(pow 1 : ArithmeticFunction ℕ) with hP
  have hσ : (↑(ArithmeticFunction.sigma 1 : ArithmeticFunction ℕ) : ArithmeticFunction ℂ) = Z * P := by
    rw [hZ, hP, ← natCoe_mul, zeta_mul_pow_eq_sigma]
  have hPterm : ∀ n, term (fun n => P n) s n = term 1 (s - 1) n := by
    intro n
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · rw [term_of_ne_zero hn, term_of_ne_zero hn]
      have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn
      simp only [hP, natCoe_apply, pow_apply, one_ne_zero, false_and, if_false, pow_one,
        Pi.one_apply]
      rw [Complex.cpow_sub _ _ hn', Complex.cpow_one]
      field_simp
  have hZs : LSeriesSummable (fun n => Z n) s := by
    have := LSeriesSummable_zeta_iff.mpr hs1
    simpa [hZ] using this
  have hPs : LSeriesSummable (fun n => P n) s := by
    have h1 := LSeriesSummable_one_iff.mpr hs2
    unfold LSeriesSummable at h1 ⊢
    have e : term (fun n => P n) s = term 1 (s - 1) := funext hPterm
    rw [e]; exact h1
  have hZL : LSeries (fun n => Z n) s = riemannZeta s := by
    rw [← LSeries_zeta_eq_riemannZeta hs1]
    simp [hZ]
  have hPL : LSeries (fun n => P n) s = riemannZeta (s - 1) := by
    rw [← LSeries_one_eq_riemannZeta hs2]
    unfold LSeries
    simp only [hPterm]
  have hmul := LSeries_mul' hZs hPs
  rw [hZL, hPL, ← hσ] at hmul
  rw [← hmul]
  unfold LSeries
  congr 1
  funext m
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  · rw [term_of_ne_zero hm]
    simp [natCoe_apply]
