import OMAStatements.S_arxiv_2509_17590
import Mathlib

open MeasureTheory

lemma o_pt (y L : ℝ) (hL : 0 < L) :
    (max y 0) ^ 2 ≤ 4 / (Real.exp 1 ^ 2 * L ^ 2) * Real.exp (L * y) := by
  rcases le_or_gt y 0 with hy | hy
  · rw [max_eq_right hy]; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    positivity
  · rw [max_eq_left hy.le]
    set z := L * y / 2 with hz
    have h1 : z ≤ Real.exp (z - 1) := by linarith [Real.add_one_le_exp (z - 1)]
    have hz0 : 0 ≤ z := by positivity
    have h2 : z ^ 2 ≤ Real.exp (z - 1) ^ 2 := pow_le_pow_left₀ hz0 h1 2
    have h3 : Real.exp (z - 1) ^ 2 * Real.exp 1 ^ 2 = Real.exp (L * y) := by
      rw [← mul_pow, ← Real.exp_add, ← Real.exp_nat_mul]; push_cast; congr 1; rw [hz]; ring
    have hy2 : y ^ 2 = 4 * z ^ 2 / L ^ 2 := by rw [hz]; field_simp; ring
    rw [hy2, ← h3]
    have he : 0 < Real.exp 1 ^ 2 := by positivity
    rw [div_le_iff₀ (by positivity)]
    field_simp
    nlinarith [h2, he]

theorem o_main : ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → ℝ) (σ : ℝ), Measurable X → 0 < σ ^ 2 →
    (∀ l : ℝ, 0 < l → ∫⁻ ω, ENNReal.ofReal (Real.exp (l * X ω)) ∂P ≤
        ENNReal.ofReal (Real.exp (l ^ 2 * σ ^ 2 / 2))) →
    ∀ a : ℝ, 0 < a →
      ∫⁻ ω, ENNReal.ofReal ((max (X ω - a) 0) ^ 2) ∂P ≤
        ENNReal.ofReal (2 * σ ^ 2 * Real.exp (-(a ^ 2 / (2 * σ ^ 2)))) := by
  intro Ω _ P _ X σ hX hv hmgf a ha
  set v := σ ^ 2 with hvdef
  set L := (a + Real.sqrt (2 * v)) / v with hLdef
  have hs0 : 0 < Real.sqrt (2 * v) := Real.sqrt_pos.2 (by linarith)
  have hL : 0 < L := by positivity
  set K := 4 / (Real.exp 1 ^ 2 * L ^ 2) with hK
  have hK0 : 0 ≤ K := by positivity
  calc ∫⁻ ω, ENNReal.ofReal ((max (X ω - a) 0) ^ 2) ∂P
      ≤ ∫⁻ ω, ENNReal.ofReal (K * Real.exp (-(L * a))) * ENNReal.ofReal (Real.exp (L * X ω)) ∂P := by
        apply lintegral_mono
        intro ω
        dsimp only
        rw [← ENNReal.ofReal_mul (by positivity)]
        apply ENNReal.ofReal_le_ofReal
        have := o_pt (X ω - a) L hL
        calc (max (X ω - a) 0) ^ 2 ≤ K * Real.exp (L * (X ω - a)) := this
          _ = K * Real.exp (-(L * a)) * Real.exp (L * X ω) := by
            rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    _ = ENNReal.ofReal (K * Real.exp (-(L * a))) * ∫⁻ ω, ENNReal.ofReal (Real.exp (L * X ω)) ∂P := by
        rw [lintegral_const_mul]
        exact ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (hX.const_mul L))
    _ ≤ ENNReal.ofReal (K * Real.exp (-(L * a))) * ENNReal.ofReal (Real.exp (L ^ 2 * v / 2)) := by
        gcongr; exact hmgf L hL
    _ = ENNReal.ofReal (K * Real.exp (-(L * a)) * Real.exp (L ^ 2 * v / 2)) := by
        rw [← ENNReal.ofReal_mul (by positivity)]
    _ ≤ ENNReal.ofReal (2 * v * Real.exp (-(a ^ 2 / (2 * v)))) := by
        apply ENNReal.ofReal_le_ofReal
        have hs2 : Real.sqrt (2 * v) ^ 2 = 2 * v := Real.sq_sqrt (by linarith)
        have hexp : -(L * a) + L ^ 2 * v / 2 = 1 + -(a ^ 2 / (2 * v)) := by
          rw [hLdef]; field_simp; linear_combination hs2
        rw [mul_assoc, ← Real.exp_add, hexp, Real.exp_add]
        have hL2 : 2 / v ≤ L ^ 2 := by
          rw [hLdef, div_pow, le_div_iff₀ (by positivity)]
          have : 2 * v ≤ (a + Real.sqrt (2 * v)) ^ 2 := by nlinarith
          calc 2 / v * v ^ 2 = 2 * v := by field_simp
            _ ≤ _ := this
        have hK' : K ≤ 2 * v / Real.exp 1 ^ 2 := by
          rw [hK, div_le_div_iff₀ (by positivity) (by positivity)]
          have : 2 * Real.exp 1 ^ 2 ≤ Real.exp 1 ^ 2 * L ^ 2 * v := by
            have h := mul_le_mul_of_nonneg_left hL2 (show 0 ≤ Real.exp 1 ^ 2 * v by positivity)
            rw [show Real.exp 1 ^ 2 * v * (2 / v) = 2 * Real.exp 1 ^ 2 by field_simp] at h
            linarith
          nlinarith [Real.exp_pos 1]
        have he1 : 1 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        have hE := Real.exp_pos (-(a ^ 2 / (2 * v)))
        have : K * Real.exp 1 ≤ 2 * v := by
          calc K * Real.exp 1 ≤ 2 * v / Real.exp 1 ^ 2 * Real.exp 1 :=
                mul_le_mul_of_nonneg_right hK' (Real.exp_pos 1).le
            _ = 2 * v / Real.exp 1 := by field_simp
            _ ≤ 2 * v := div_le_self (by linarith) he1
        calc K * (Real.exp 1 * Real.exp (-(a ^ 2 / (2 * v)))) =
            (K * Real.exp 1) * Real.exp (-(a ^ 2 / (2 * v))) := by ring
          _ ≤ 2 * v * Real.exp (-(a ^ 2 / (2 * v))) := mul_le_mul_of_nonneg_right this hE.le

theorem OMA.solution : type_of% @OMA.S_arxiv_2509_17590.main := by
  exact o_main
