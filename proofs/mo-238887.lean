import OMAStatements.S_mo_238887
import Mathlib

/-!
# MathOverflow 238887: the conditional entropy lower bound for estimation error

Disintegrate the squared error along the side information, apply the unconditional bound to each
conditional law `κ y` with the constant estimate `estimate y`, and average. The averaging step
(Jensen for `h ↦ c · exp (2h)`) is done with the tangent line inequality
`exp (2H) (1 + 2D - 2H) ≤ exp (2D)` at `H = ∫ D dν`.
-/

open MeasureTheory ProbabilityTheory OMA.S_mo_238887
open scoped ENNReal

theorem OMA.solution : type_of% @OMA.S_mo_238887.main := by
  intro Y _ ν _ κ _ est he hd hi hh hU
  set D : Y → ℝ := fun y => differentialEntropy (κ y) with hD
  set H : ℝ := ∫ y, D y ∂ν with hH
  set c : ℝ := (2 * Real.pi * Real.exp 1)⁻¹ with hc
  have hc0 : 0 < c := by rw [hc]; positivity
  set K : ℝ := c * Real.exp (2 * H) with hK
  have hint : Integrable (fun y => K * ((1 - 2 * H) + 2 * D y)) ν :=
    ((integrable_const _).add (hh.const_mul 2)).const_mul K
  have hval : ∫ y, K * ((1 - 2 * H) + 2 * D y) ∂ν = entropyBound H := by
    rw [integral_const_mul, integral_add (integrable_const _) (hh.const_mul 2),
      integral_const_mul, integral_const]
    simp only [probReal_univ, one_smul]
    rw [entropyBound, hK, ← hH]
    ring
  have hmeas : Measurable fun p : Y × ℝ => ENNReal.ofReal ((p.2 - est p.1) ^ 2) :=
    ((measurable_snd.sub (he.comp measurable_fst)).pow_const 2).ennreal_ofReal
  calc ENNReal.ofReal (entropyBound H)
      = ENNReal.ofReal (∫ y, K * ((1 - 2 * H) + 2 * D y) ∂ν) := by rw [hval]
    _ ≤ ∫⁻ y, ENNReal.ofReal (K * ((1 - 2 * H) + 2 * D y)) ∂ν := by
        have hpos : Integrable (fun y => max (K * ((1 - 2 * H) + 2 * D y)) 0) ν := hint.pos_part
        calc ENNReal.ofReal (∫ y, K * ((1 - 2 * H) + 2 * D y) ∂ν)
            ≤ ENNReal.ofReal (∫ y, max (K * ((1 - 2 * H) + 2 * D y)) 0 ∂ν) :=
              ENNReal.ofReal_le_ofReal (integral_mono hint hpos (fun y => le_max_left _ _))
          _ = ∫⁻ y, ENNReal.ofReal (max (K * ((1 - 2 * H) + 2 * D y)) 0) ∂ν :=
              ofReal_integral_eq_lintegral_ofReal hpos (ae_of_all _ fun y => le_max_right _ _)
          _ = ∫⁻ y, ENNReal.ofReal (K * ((1 - 2 * H) + 2 * D y)) ∂ν := by
              congr 1
              funext y
              rcases le_total (K * ((1 - 2 * H) + 2 * D y)) 0 with h | h
              · rw [max_eq_right h, ENNReal.ofReal_zero, ENNReal.ofReal_of_nonpos h]
              · rw [max_eq_left h]
    _ ≤ ∫⁻ y, ENNReal.ofReal (entropyBound (D y)) ∂ν := by
        apply lintegral_mono
        intro y
        apply ENNReal.ofReal_le_ofReal
        rw [entropyBound, hK]
        have h1 := Real.add_one_le_exp (2 * D y - 2 * H)
        have h2 : Real.exp (2 * D y) = Real.exp (2 * H) * Real.exp (2 * D y - 2 * H) := by
          rw [← Real.exp_add]; ring_nf
        rw [h2]
        have h3 : 0 < Real.exp (2 * H) := Real.exp_pos _
        have h4 : Real.exp (2 * H) * ((1 - 2 * H) + 2 * D y) ≤
            Real.exp (2 * H) * Real.exp (2 * D y - 2 * H) := by
          apply mul_le_mul_of_nonneg_left _ h3.le
          linarith
        calc c * Real.exp (2 * H) * ((1 - 2 * H) + 2 * D y)
            = c * (Real.exp (2 * H) * ((1 - 2 * H) + 2 * D y)) := by ring
          _ ≤ c * (Real.exp (2 * H) * Real.exp (2 * D y - 2 * H)) :=
              mul_le_mul_of_nonneg_left h4 hc0.le
          _ = (2 * Real.pi * Real.exp 1)⁻¹ * (Real.exp (2 * H) * Real.exp (2 * D y - 2 * H)) := by
              rw [hc]
    _ ≤ ∫⁻ y, ∫⁻ x, ENNReal.ofReal ((x - est y) ^ 2) ∂(κ y) ∂ν := by
        apply lintegral_mono_ae
        filter_upwards [hd, hi] with y h1 h2
        exact hU (κ y) h1 h2 (est y)
    _ = ∫⁻ p : Y × ℝ, ENNReal.ofReal ((p.2 - est p.1) ^ 2) ∂(ν ⊗ₘ κ) :=
        (Measure.lintegral_compProd hmeas).symm
