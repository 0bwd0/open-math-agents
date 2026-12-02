import OMAReductions.R_mo_209664_R1

-- Credit: @ashikul

namespace AgreementNonDyadic

private theorem irrational_of_conjugate (x y : ℝ) (hp : x * y = 1)
    (hd : x - y = 2 * Real.sqrt 2 ∨ y - x = 2 * Real.sqrt 2) : Irrational x := by
  rintro ⟨q, hq⟩
  have hx : x ≠ 0 := by intro e; simp [e] at hp
  have hy : y = 1 / x := (eq_div_iff hx).2 (by rw [mul_comm]; exact hp)
  rw [hy] at hd
  apply irrational_sqrt_two
  rcases hd with hd | hd
  · refine ⟨(q - 1/q)/2, ?_⟩
    push_cast
    rw [hq]
    linarith
  · refine ⟨(1/q - q)/2, ?_⟩
    push_cast
    rw [hq]
    linarith

private theorem irrational_signed (mode : Bool) :
    Irrational (if mode then Real.sqrt 3 + Real.sqrt 2 else Real.sqrt 3 - Real.sqrt 2) := by
  have h2 := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have h3 := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  cases mode
  · exact irrational_of_conjugate _ (Real.sqrt 3 + Real.sqrt 2)
      (by nlinarith only [h2, h3]) (.inr (by ring))
  · exact irrational_of_conjugate _ (Real.sqrt 3 - Real.sqrt 2)
      (by nlinarith only [h2, h3]) (.inl (by ring))

open OMA.R_mo_209664_R1 in
theorem nondyadic : H1 := by
  intro n z hz
  obtain ⟨C, hC0, hC, hstep⟩ := agreement_tails
  obtain ⟨p, hp⟩ := agreement_prefix hstep n
  rw [hC0, hz] at hp
  have ht : C n = ((z-p : ℤ) : ℝ) := by push_cast; linarith
  obtain ⟨lo, hi⟩ := hC n
  rw [ht] at lo hi
  have low : 0 ≤ z-p := by exact_mod_cast lo
  have high : z-p ≤ 1 := by exact_mod_cast hi
  have hz' : C n = 0 ∨ C n = 1 := by
    rw [ht]
    rcases (show z-p = 0 ∨ z-p = 1 by omega) with e | e <;> simp [e]
  have impossible (mode : Bool) (he : (if mode then C n else 1-C n) = 0) : False := by
    obtain ⟨D, T, u, form, bounds, bounded, ds, ts, shift⟩ := signed_tails C hC hstep mode
    have hD : |D n| ≤ 0 := by
      simpa only [form n, he] using tail_domination bounds bounded ds ts n
    obtain ⟨k, hk⟩ := shift n
    rw [abs_nonpos_iff.mp hD, add_zero] at hk
    apply irrational_signed mode
    refine ⟨(k : ℚ) / 2^n, ?_⟩
    push_cast
    apply (div_eq_iff (by positivity : (2 : ℝ)^n ≠ 0)).2
    rw [mul_comm]
    exact hk.symm
  rcases hz' with h | h
  · exact impossible true (by simpa using h)
  · exact impossible false (by simp [h])

end AgreementNonDyadic

theorem OMA.solution : OMA.R_mo_209664_R1.H1 := AgreementNonDyadic.nondyadic
