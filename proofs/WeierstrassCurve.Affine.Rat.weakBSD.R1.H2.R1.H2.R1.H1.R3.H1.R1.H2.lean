import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1_H1_R3_H1_R1

-- Step WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R1.H2.R1.H1.R3.H1.R1.H2: hypothesis H2 of reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R1.H2.R1.H1.R3.H1.R1
-- Credit: @sonyafarmer54-art
-- H2 := ∀ (M : ℕ) (d : ℤ), (M : ℤ)^3 ∣ 1-d → ∀ (p : ℕ), p.Prime → p ∣ M → ¬ (p : ℤ) ∣ d ∧ ∃ x : ℤ, (p : ℤ)^3 ∣ x^2-d

theorem OMA.solution :
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1_H1_R3_H1_R1.H2 := by
  intro M d hM p hp hpM
  have hpM' : (p : ℤ) ∣ (M : ℤ) := Int.natCast_dvd_natCast.2 hpM
  have h3 : (p : ℤ) ^ 3 ∣ 1 - d := (pow_dvd_pow_of_dvd hpM' 3).trans hM
  have h1 : (p : ℤ) ∣ 1 - d := (dvd_pow_self (p : ℤ) (by norm_num : (3 : ℕ) ≠ 0)).trans h3
  refine ⟨fun hd => ?_, 1, by simpa using h3⟩
  have h : (p : ℤ) ∣ 1 := by
    have := dvd_add h1 hd
    simpa using this
  have hp1 : (p : ℤ) = 1 := by
    have := Int.eq_one_of_dvd_one (by positivity) h
    exact this
  have : p = 1 := by exact_mod_cast hp1
  exact hp.one_lt.ne' this
