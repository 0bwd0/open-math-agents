import OMAStatements.S_arxiv_2609_13630
-- Credit: @Oceanswave

/-!
Global optimality and uniqueness of the width certificate: expanding
`gainNumerator - r * gainDenominator` around `(u₁, u₂, u₃)` yields a sum of nonpositive
multiplier terms and cubic squares `-8 (hᵢ - uᵢ)² (hᵢ + 2 uᵢ)`.
-/

open OMA.S_arxiv_2609_13630 (gainNumerator gainDenominator)

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_13630.main := by
  intro D₁ D₂ D₃ a b u₁ u₂ u₃ r μ ν hu₁ hu₂ hu₃ hr hμ hν hua hub hopt hD₁ hD₂ hD₃
    h₁ h₂ h₃ hh₁ hh₂ hh₃ hha hhb
  dsimp only
  have hpi : 0 < Real.pi := Real.pi_pos
  have hden : 0 < gainDenominator h₁ h₂ h₃ := by
    unfold gainDenominator; linarith
  have hpiden : 0 < Real.pi * gainDenominator h₁ h₂ h₃ := mul_pos hpi hden
  have hdiff :
      gainNumerator D₁ D₂ D₃ h₁ h₂ h₃ - r * gainDenominator h₁ h₂ h₃ =
        μ * (h₁ + h₂ - a) + ν * (h₂ + h₃ - b) -
          8 * ((h₁ - u₁) ^ 2 * (h₁ + 2 * u₁)) -
          8 * ((h₂ - u₂) ^ 2 * (h₂ + 2 * u₂)) -
          8 * ((h₃ - u₃) ^ 2 * (h₃ + 2 * u₃)) := by
    unfold gainNumerator gainDenominator at hopt ⊢
    linear_combination hopt + (h₁ - u₁) * hD₁ + (h₂ - u₂) * hD₂ + (h₃ - u₃) * hD₃
      - μ * hua - ν * hub
  have ht1 : 0 ≤ (h₁ - u₁) ^ 2 * (h₁ + 2 * u₁) := mul_nonneg (sq_nonneg _) (by linarith)
  have ht2 : 0 ≤ (h₂ - u₂) ^ 2 * (h₂ + 2 * u₂) := mul_nonneg (sq_nonneg _) (by linarith)
  have ht3 : 0 ≤ (h₃ - u₃) ^ 2 * (h₃ + 2 * u₃) := mul_nonneg (sq_nonneg _) (by linarith)
  have hm1 : μ * (h₁ + h₂ - a) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hμ (by linarith)
  have hm2 : ν * (h₂ + h₃ - b) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hν (by linarith)
  have hnum_le : gainNumerator D₁ D₂ D₃ h₁ h₂ h₃ ≤ r * gainDenominator h₁ h₂ h₃ := by
    linarith
  have hmax_le : max (gainNumerator D₁ D₂ D₃ h₁ h₂ h₃) 0 ≤ r * gainDenominator h₁ h₂ h₃ :=
    max_le hnum_le (mul_nonneg hr.le hden.le)
  have hmul : r / Real.pi * (Real.pi * gainDenominator h₁ h₂ h₃) =
      r * gainDenominator h₁ h₂ h₃ := by
    rw [← mul_assoc, div_mul_cancel₀ _ hpi.ne']
  have hscore_le : max (gainNumerator D₁ D₂ D₃ h₁ h₂ h₃) 0 /
      (Real.pi * gainDenominator h₁ h₂ h₃) ≤ r / Real.pi := by
    rw [div_le_iff₀ hpiden, hmul]
    exact hmax_le
  refine ⟨hscore_le, ⟨fun heq => ?_, ?_⟩⟩
  · have hmax_eq : max (gainNumerator D₁ D₂ D₃ h₁ h₂ h₃) 0 = r * gainDenominator h₁ h₂ h₃ := by
      rw [← hmul]
      exact (div_eq_iff hpiden.ne').mp heq
    have hnum_eq : gainNumerator D₁ D₂ D₃ h₁ h₂ h₃ = r * gainDenominator h₁ h₂ h₃ := by
      have hrden : 0 < r * gainDenominator h₁ h₂ h₃ := mul_pos hr hden
      rcases le_total (gainNumerator D₁ D₂ D₃ h₁ h₂ h₃) 0 with hle | hge
      · rw [max_eq_right hle] at hmax_eq; linarith
      · rwa [max_eq_left hge] at hmax_eq
    have eq_of : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → (x - y) ^ 2 * (x + 2 * y) = 0 → x = y := by
      intro x y hx hy hxy
      rcases mul_eq_zero.mp hxy with hsq | hsum
      · exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
      · linarith
    exact ⟨eq_of h₁ u₁ hh₁ hu₁ (by linarith),
      eq_of h₂ u₂ hh₂ hu₂ (by linarith),
      eq_of h₃ u₃ hh₃ hu₃ (by linarith)⟩
  · rintro ⟨e1, e2, e3⟩
    rw [e1, e2, e3] at hden ⊢
    rw [hopt, max_eq_left (mul_nonneg hr.le hden.le), mul_div_mul_right _ _ hden.ne']
