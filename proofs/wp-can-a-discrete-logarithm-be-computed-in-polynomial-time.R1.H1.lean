import OMAReductions.R_wp_can_a_discrete_logarithm_be_computed_in_polynomial_time_R1

open OMA.S_wp_can_a_discrete_logarithm_be_computed_in_polynomial_time

theorem OMA.solution : OMA.R_wp_can_a_discrete_logarithm_be_computed_in_polynomial_time_R1.H1 := by
  rintro ⟨f, hf_poly, hf_odd⟩
  refine ⟨f, hf_poly, fun p g h hp hg hh hord hh0 => ?_⟩
  by_cases hp2 : p = 2
  · subst hp2
    have hh1 : h = 1 := by
      have : h ≠ 0 := by
        intro h0
        subst h0
        exact hh0 (by simp)
      omega
    have hg1 : (g : ZMod 2) = 1 := orderOf_eq_one_iff.mp (by simpa using hord)
    rw [hg1, one_pow, hh1, Nat.cast_one]
  · have hp_odd : Odd p := hp.odd_of_ne_two hp2
    have hp3 : 3 ≤ p := by
      have := hp.two_le
      omega
    have hh1 : 1 ≤ h := by
      by_contra hlt
      have h0 : h = 0 := by omega
      subst h0
      exact hh0 (by simp)
    have hg2 : 2 ≤ g := by
      by_contra hlt
      have hg01 : g = 0 ∨ g = 1 := by omega
      rcases hg01 with rfl | rfl
      · have h0 : orderOf (0 : ZMod p) = 0 := by
          haveI : NeZero p := ⟨hp.ne_zero⟩
          rw [orderOf_eq_zero_iff]
          intro hfin
          obtain ⟨k, hk, hk1⟩ := hfin.exists_pow_eq_one
          rw [zero_pow hk.ne'] at hk1
          haveI : Nontrivial (ZMod p) := ZMod.nontrivial_iff.mpr hp.ne_one
          exact zero_ne_one hk1
        simp only [Nat.cast_zero] at hord
        omega
      · simp only [Nat.cast_one, orderOf_one] at hord
        omega
    have hlucas : ∀ q : ℕ, q.Prime → q ∣ (p - 1) → ¬ g ^ ((p - 1) / q) ≡ 1 [MOD p] := by
      intro q hq hqd hmod
      have hz : (g : ZMod p) ^ ((p - 1) / q) = 1 := by
        have h1 := (ZMod.natCast_eq_natCast_iff (g ^ ((p - 1) / q)) 1 p).mpr hmod
        simpa using h1
      have hdvd : orderOf (g : ZMod p) ∣ (p - 1) / q := orderOf_dvd_of_pow_eq_one hz
      rw [hord] at hdvd
      have hq_pos : 0 < (p - 1) / q := Nat.div_pos (Nat.le_of_dvd (by omega) hqd) hq.pos
      have hle : p - 1 ≤ (p - 1) / q := Nat.le_of_dvd hq_pos hdvd
      have hlt : (p - 1) / q < p - 1 := Nat.div_lt_self (by omega) hq.one_lt
      omega
    have hres := hf_odd p g h hp hp_odd hg2 hg hh1 hh hlucas
    have hz := (ZMod.natCast_eq_natCast_iff _ _ p).mpr hres
    simpa using hz
