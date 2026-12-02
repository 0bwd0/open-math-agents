import OMAStatements.S_mo_280610

namespace OMA.X_mo_280610

open OMA.S_mo_280610

theorem w_ne_one : Complex.exp ((2 * Real.pi / 3 : ℝ) * Complex.I) ≠ 1 := by
  intro h
  rw [Complex.exp_eq_one_iff] at h
  obtain ⟨n, hn⟩ := h
  have h2 : ((2 * Real.pi / 3 : ℝ) : ℂ) = (n : ℂ) * (2 * Real.pi) := by
    have hI : Complex.I ≠ 0 := Complex.I_ne_zero
    have := hn
    field_simp at this ⊢
    linear_combination this
  have h3 : (2 * Real.pi / 3 : ℝ) = (n : ℝ) * (2 * Real.pi) := by exact_mod_cast h2
  have hpi := Real.pi_pos
  have h4 : (n : ℝ) = 1 / 3 := by
    field_simp at h3 ⊢
    nlinarith
  have h5 : (0 : ℤ) < n := by exact_mod_cast (show (0 : ℝ) < n by rw [h4]; norm_num)
  have h6 : (n : ℝ) < 1 := by rw [h4]; norm_num
  have h7 : n < 1 := by exact_mod_cast h6
  omega

theorem sum_zero :
    Complex.exp ((4 * Real.pi / 3 : ℝ) * Complex.I) + Complex.exp ((2 * Real.pi / 3 : ℝ) * Complex.I)
      + Complex.exp ((2 * Real.pi : ℝ) * Complex.I) = 0 := by
  set w := Complex.exp ((2 * Real.pi / 3 : ℝ) * Complex.I) with hw
  have e2 : Complex.exp ((4 * Real.pi / 3 : ℝ) * Complex.I) = w ^ 2 := by
    rw [hw, ← Complex.exp_nat_mul]; push_cast; ring_nf
  have e3 : Complex.exp ((2 * Real.pi : ℝ) * Complex.I) = w ^ 3 := by
    rw [hw, ← Complex.exp_nat_mul]; push_cast; ring_nf
  have e1 : Complex.exp ((2 * Real.pi : ℝ) * Complex.I) = 1 := by
    push_cast; exact Complex.exp_two_pi_mul_I
  have hw3 : w ^ 3 = 1 := by rw [← e3, e1]
  have hne : w - 1 ≠ 0 := sub_ne_zero.mpr w_ne_one
  have : (w - 1) * (w ^ 2 + w + 1) = 0 := by linear_combination hw3
  have h0 : w ^ 2 + w + 1 = 0 := by
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h hne
    · exact h
  rw [e2, e1]; exact h0

end OMA.X_mo_280610

open OMA.S_mo_280610 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_280610.main) := by
  intro h
  have hpi := Real.pi_pos
  set l : Fin 3 → ℕ := ![1, 0, 0] with hl
  set θ : Fin 3 → ℝ := ![4 * Real.pi / 3, 2 * Real.pi / 3, 2 * Real.pi] with hθ
  have hanti : Antitone l := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all [hl] <;> omega
  have hgcd : Finset.univ.gcd (exponent l) = 1 := by
    have := Finset.gcd_dvd (s := Finset.univ) (f := exponent l) (Finset.mem_univ (1 : Fin 3))
    have h1 : exponent l 1 = 1 := by simp [exponent, hl]
    rw [h1] at this
    exact Nat.dvd_one.mp this
  have hrange : ∀ j, θ j ∈ Set.Icc 0 (2 * Real.pi) := by
    intro j
    fin_cases j <;> simp [hθ] <;> (try constructor) <;> linarith
  have hz : schur l (fun j => Complex.exp ((θ j : ℂ) * Complex.I)) = 0 := by
    have hc : columnHeight l 0 = 1 := by decide
    have hl0 : l 0 = 1 := rfl
    show Matrix.det (Matrix.of fun i j : Fin 1 => elementary (fun j => Complex.exp ((θ j : ℂ) * Complex.I))
      ((columnHeight l i.val : ℤ) - i.val + j.val)) = 0
    rw [Matrix.det_fin_one, Matrix.of_apply]
    simp only [Fin.val_zero, hc, Nat.cast_zero, sub_zero, add_zero, Nat.cast_one]
    unfold elementary
    simp only [zero_le_one, if_true, Int.toNat_one, Finset.powersetCard_one, Finset.sum_map,
      Finset.prod_singleton]
    simp only [Function.Embedding.coeFn_mk, Finset.prod_singleton, Fin.sum_univ_three]
    have := OMA.X_mo_280610.sum_zero
    simpa [hθ] using this
  obtain ⟨i, hi, hk⟩ := (h 2 l hanti rfl hgcd θ hrange).mp hz
  fin_cases i
  · have h0 := hk 0
    simp [hθ, exponent, hl] at h0
    try field_simp at h0
    try linarith
  · simp [hl] at hi
  · simp [hl] at hi
