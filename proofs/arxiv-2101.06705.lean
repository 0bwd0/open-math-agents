import OMAStatements.S_arxiv_2101_06705
import Mathlib
theorem OMA.solution : type_of% @OMA.S_arxiv_2101_06705.main := by
  intro S m hm
  ext a
  simp only [Set.mem_setOf_eq]
  constructor
  · rintro ⟨hS, ha1, t, f, hf, ht, rfl⟩
    refine ⟨hS, ha1, ?_⟩
    have hpos := hS.1
    have hE : Even ((t + f) * (t - f)) := ⟨2 * (m : ℤ), by linear_combination ht⟩
    have hpar : (Even (t + f) ↔ Even (t - f)) := by rw [Int.even_add, Int.even_sub]
    have hE1 : Even (t + f) := by
      rcases Int.even_mul.mp hE with h | h
      exacts [h, hpar.mpr h]
    have hE2 := hpar.mp hE1
    obtain ⟨u, hu⟩ := hE1
    obtain ⟨v, hv⟩ := hE2
    have h4 : (u + u) * (v + v) = 4 * (m : ℤ) := by rw [← hu, ← hv]; linear_combination ht
    have huv : u * v = m := mul_left_cancel₀ (by norm_num : (4:ℤ) ≠ 0) (by linear_combination h4)
    have hu0 : u ≠ 0 := by rintro rfl; rw [zero_mul] at huv; omega
    have hv0 : v ≠ 0 := by rintro rfl; rw [mul_zero] at huv; omega
    refine ⟨u.natAbs, v.natAbs, Int.natAbs_pos.mpr hu0, Int.natAbs_pos.mpr hv0, ?_, ?_, ?_⟩
    · intro h
      rcases Int.natAbs_eq_natAbs_iff.mp h with h | h
      · omega
      · subst h
        nlinarith [sq_nonneg v]
    · have := congrArg Int.natAbs huv
      rw [Int.natAbs_mul] at this
      simpa using this.symm
    · have e1 : ((t : ℚ) + (f : ℚ)) = 2 * (u : ℚ) := by
        have := congrArg (fun z : ℤ => (z : ℚ)) hu
        push_cast at this
        linarith
      have e2 : ((t : ℚ) - (f : ℚ)) = 2 * (v : ℚ) := by
        have := congrArg (fun z : ℤ => (z : ℚ)) hv
        push_cast at this
        linarith
      rw [e1, e2] at hpos ⊢
      rw [mul_div_mul_left _ _ two_ne_zero] at hpos ⊢
      rw [Nat.cast_natAbs, Nat.cast_natAbs]
      push_cast
      rw [← abs_div, abs_of_pos hpos]
  · rintro ⟨hS, ha1, d1, d2, h1, h2, h12, hm', rfl⟩
    refine ⟨hS, ha1, ?_⟩
    have hd2 : (d2 : ℚ) ≠ 0 := by positivity
    rcases lt_or_gt_of_ne h12 with h | h
    · refine ⟨-((d1 : ℤ) + d2), d2 - d1, by omega, ?_, ?_⟩
      · push_cast [Nat.cast_sub h.le, hm']
        ring
      · push_cast [Nat.cast_sub h.le]
        rw [div_eq_div_iff hd2 ?_]
        · ring
        · intro h0
          apply hd2
          linarith
    · refine ⟨((d1 : ℤ) + d2), d1 - d2, by omega, ?_, ?_⟩
      · push_cast [Nat.cast_sub h.le, hm']
        ring
      · push_cast [Nat.cast_sub h.le]
        rw [div_eq_div_iff hd2 ?_]
        · ring
        · intro h0
          apply hd2
          linarith
