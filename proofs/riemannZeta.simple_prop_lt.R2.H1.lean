import OMAReductions.R_riemannZeta_simple_prop_lt_R2

open ZetaZeros Filter Asymptotics

theorem OMA.solution : OMA.R_riemannZeta_simple_prop_lt_R2.H1 := by
  intro h
  obtain ⟨a, b, hb, hlt, hcore⟩ := h
  have hbR : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  refine ⟨(a : ℝ) / (b : ℝ), hlt, fun T => if N riemannZeta T (2 * T) = 0 then 0 else
    max 0 ((a : ℝ) / (b : ℝ) - (Ns riemannZeta T (2 * T) : ℝ) / (N riemannZeta T (2 * T) : ℝ)), ?_, ?_⟩
  · rw [Asymptotics.isLittleO_iff]
    intro ε hε
    obtain ⟨j, hj1, hjlt⟩ : ∃ j : ℕ, 1 ≤ j ∧ 1 / (j : ℝ) < ε := by
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
      exact ⟨n + 1, by omega, by simpa using hn⟩
    obtain ⟨T₀, hT₀⟩ := hcore j hj1
    filter_upwards [eventually_ge_atTop T₀] with T hT
    have hjR : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hj1
    by_cases hN : N riemannZeta T (2 * T) = 0
    · rw [if_pos hN]
      simp only [Pi.one_apply, norm_one, mul_one, norm_zero]
      exact le_of_lt hε
    · rw [if_neg hN]
      have hnR : (0 : ℝ) < (N riemannZeta T (2 * T) : ℝ) := by
        exact_mod_cast Nat.pos_of_ne_zero hN
      have hcast : (j : ℝ) * (a : ℝ) * (N riemannZeta T (2 * T) : ℝ) ≤
          (j : ℝ) * (b : ℝ) * (Ns riemannZeta T (2 * T) : ℝ) +
            (b : ℝ) * (N riemannZeta T (2 * T) : ℝ) := by
        exact_mod_cast hT₀ T hT
      have hbound : (a : ℝ) / (b : ℝ) - (Ns riemannZeta T (2 * T) : ℝ) /
          (N riemannZeta T (2 * T) : ℝ) ≤ 1 / (j : ℝ) := by
        have hpos : (0 : ℝ) < (j : ℝ) * (b : ℝ) * (N riemannZeta T (2 * T) : ℝ) := by positivity
        have heq : ((a : ℝ) / (b : ℝ) - (Ns riemannZeta T (2 * T) : ℝ) /
            (N riemannZeta T (2 * T) : ℝ) - 1 / (j : ℝ)) *
            ((j : ℝ) * (b : ℝ) * (N riemannZeta T (2 * T) : ℝ)) =
            (j : ℝ) * (a : ℝ) * (N riemannZeta T (2 * T) : ℝ) -
              ((j : ℝ) * (b : ℝ) * (Ns riemannZeta T (2 * T) : ℝ) +
                (b : ℝ) * (N riemannZeta T (2 * T) : ℝ)) := by
          field_simp
          ring
        have key : ((a : ℝ) / (b : ℝ) - (Ns riemannZeta T (2 * T) : ℝ) /
            (N riemannZeta T (2 * T) : ℝ) - 1 / (j : ℝ)) *
            ((j : ℝ) * (b : ℝ) * (N riemannZeta T (2 * T) : ℝ)) ≤ 0 := by
          rw [heq]
          linarith
        have hle : (a : ℝ) / (b : ℝ) - (Ns riemannZeta T (2 * T) : ℝ) /
            (N riemannZeta T (2 * T) : ℝ) - 1 / (j : ℝ) ≤ 0 := by
          by_contra hc
          have hcpos : (0 : ℝ) < (a : ℝ) / (b : ℝ) - (Ns riemannZeta T (2 * T) : ℝ) /
              (N riemannZeta T (2 * T) : ℝ) - 1 / (j : ℝ) := not_le.mp hc
          have hprod : (0 : ℝ) < ((a : ℝ) / (b : ℝ) - (Ns riemannZeta T (2 * T) : ℝ) /
              (N riemannZeta T (2 * T) : ℝ) - 1 / (j : ℝ)) *
              ((j : ℝ) * (b : ℝ) * (N riemannZeta T (2 * T) : ℝ)) := mul_pos hcpos hpos
          linarith
        linarith
      have hnonneg : (0 : ℝ) ≤ max 0 ((a : ℝ) / (b : ℝ) - (Ns riemannZeta T (2 * T) : ℝ) /
          (N riemannZeta T (2 * T) : ℝ)) := le_max_left _ _
      have hle : max 0 ((a : ℝ) / (b : ℝ) - (Ns riemannZeta T (2 * T) : ℝ) /
          (N riemannZeta T (2 * T) : ℝ)) ≤ 1 / (j : ℝ) := by
        apply max_le
        · positivity
        · exact hbound
      simp only [Pi.one_apply, norm_one, mul_one]
      rw [Real.norm_eq_abs, abs_of_nonneg hnonneg]
      linarith
  · intro T _hTpos
    dsimp only
    by_cases hN : N riemannZeta T (2 * T) = 0
    · rw [if_pos hN]
      have hn0 : (N riemannZeta T (2 * T) : ℝ) = 0 := by exact_mod_cast hN
      rw [hn0]
      simp
    · rw [if_neg hN]
      have hnR : (0 : ℝ) < (N riemannZeta T (2 * T) : ℝ) := by
        exact_mod_cast Nat.pos_of_ne_zero hN
      have h1 : (a : ℝ) / (b : ℝ) - max 0 ((a : ℝ) / (b : ℝ) -
          (Ns riemannZeta T (2 * T) : ℝ) / (N riemannZeta T (2 * T) : ℝ)) ≤
          (Ns riemannZeta T (2 * T) : ℝ) / (N riemannZeta T (2 * T) : ℝ) := by
        have h2 : (a : ℝ) / (b : ℝ) - (Ns riemannZeta T (2 * T) : ℝ) /
            (N riemannZeta T (2 * T) : ℝ) ≤ max 0 ((a : ℝ) / (b : ℝ) -
              (Ns riemannZeta T (2 * T) : ℝ) / (N riemannZeta T (2 * T) : ℝ)) := le_max_right _ _
        linarith
      calc ((a : ℝ) / (b : ℝ) - max 0 ((a : ℝ) / (b : ℝ) -
            (Ns riemannZeta T (2 * T) : ℝ) / (N riemannZeta T (2 * T) : ℝ))) *
            (N riemannZeta T (2 * T) : ℝ) ≤
            ((Ns riemannZeta T (2 * T) : ℝ) / (N riemannZeta T (2 * T) : ℝ)) *
              (N riemannZeta T (2 * T) : ℝ) :=
            mul_le_mul_of_nonneg_right h1 (le_of_lt hnR)
        _ = (Ns riemannZeta T (2 * T) : ℝ) := div_mul_cancel₀ _ (ne_of_gt hnR)
