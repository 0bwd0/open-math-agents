import OMAStatements.S_mo_194409

theorem OMA.solution : type_of% @OMA.S_mo_194409.main := by
  have gen : ∀ (N : ℕ) (w : ℂ), w ^ N = 1 → 0 < N → w ≠ 0 ∧ starRingEnd ℂ w = w ^ (N - 1) := by
    intro N w h hN
    have hw0 : w ≠ 0 := by rintro rfl; rw [zero_pow hN.ne'] at h; exact zero_ne_one h
    refine ⟨hw0, ?_⟩
    have hn : ‖w‖ = 1 := Complex.norm_eq_one_of_pow_eq_one h hN.ne'
    have h1 : w * starRingEnd ℂ w = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hn]; simp
    have h2 : w * w ^ (N - 1) = 1 := by
      rw [← pow_succ']; rwa [Nat.sub_add_cancel hN]
    exact mul_left_cancel₀ hw0 (h1.trans h2.symm)
  have nrm : ∀ z : ℂ, ((‖z‖ ^ 2 : ℝ) : ℂ) = z * starRingEnd ℂ z := by
    intro z; rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  constructor
  · intro w h
    obtain ⟨hw0, hc⟩ := gen 7 w h (by norm_num)
    by_cases w1 : w = 1
    · subst w1; refine ⟨9, ?_⟩
      apply Complex.ofReal_injective
      rw [nrm]; simp; norm_num
    · refine ⟨2, ?_⟩
      apply Complex.ofReal_injective
      have hS : w ^ 6 + w ^ 5 + w ^ 4 + w ^ 3 + w ^ 2 + w ^ 1 + 1 = 0 := by
        have : (w - 1) * (w ^ 6 + w ^ 5 + w ^ 4 + w ^ 3 + w ^ 2 + w ^ 1 + 1) = 0 := by
          linear_combination h
        exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 w1)
      rw [nrm]
      simp only [map_add, map_pow, map_one, hc, Nat.reduceSub]
      push_cast
      linear_combination (1 * w^0 * (w^0 + w^7 + w^14) + 1 * w^2 * (w^0) + 1 * w^5 * (w^0 + w^7) + 1 * w^0 * (w^0) + 1 * w^4 * (w^0 + w^7)) * h + hS
  · intro w h
    obtain ⟨hw0, hc⟩ := gen 13 w h (by norm_num)
    by_cases w1 : w = 1
    · subst w1; refine ⟨16, ?_⟩
      apply Complex.ofReal_injective
      rw [nrm]; simp; norm_num
    · refine ⟨3, ?_⟩
      apply Complex.ofReal_injective
      have hS : w ^ 12 + w ^ 11 + w ^ 10 + w ^ 9 + w ^ 8 + w ^ 7 + w ^ 6 + w ^ 5 + w ^ 4 + w ^ 3 + w ^ 2 + w ^ 1 + 1 = 0 := by
        have : (w - 1) * (w ^ 12 + w ^ 11 + w ^ 10 + w ^ 9 + w ^ 8 + w ^ 7 + w ^ 6 + w ^ 5 + w ^ 4 + w ^ 3 + w ^ 2 + w ^ 1 + 1) = 0 := by
          linear_combination h
        exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 w1)
      rw [nrm]
      simp only [map_add, map_pow, map_one, hc, Nat.reduceSub]
      push_cast
      linear_combination (1 * w^0 * (w^0 + w^13 + w^26 + w^39 + w^52 + w^65) + 1 * w^1 * (w^0 + w^13 + w^26 + w^39 + w^52) + 1 * w^4 * (w^0 + w^13) + 1 * w^12 * (w^0 + w^13 + w^26 + w^39 + w^52) + 1 * w^0 * (w^0 + w^13 + w^26 + w^39 + w^52) + 1 * w^3 * (w^0 + w^13) + 1 * w^9 * (w^0 + w^13 + w^26 + w^39 + w^52) + 1 * w^10 * (w^0 + w^13 + w^26 + w^39) + 1 * w^0 * (w^0 + w^13) + 1 * w^7 * (w^0 + w^13 + w^26 + w^39 + w^52) + 1 * w^8 * (w^0 + w^13 + w^26 + w^39) + 1 * w^11 * (w^0)) * h + hS
