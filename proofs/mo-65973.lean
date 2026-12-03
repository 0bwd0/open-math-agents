import OMAStatements.S_mo_65973
import Mathlib

namespace OMA.S_mo_65973

open MeasureTheory Filter Topology

theorem disproof_aux : ¬ (type_of% @OMA.S_mo_65973.main) := by
  intro hmain
  have hspec := hmain 1 le_rfl 4 (by norm_num) (1 / 100) (by norm_num) (by norm_num)
  have hlow0 : wilsonCCLower 1 0 4 ≤ (1 / 100 : ℝ) := by
    simp [wilsonCCLower]
  have hup0 : (1 / 100 : ℝ) ≤ wilsonCCUpper 1 0 4 := by
    simp only [wilsonCCUpper, show (0 : ℕ) ≠ 1 by decide, ↓reduceIte, Nat.cast_zero, Nat.cast_one]
    refine le_min (by norm_num) ?_
    have hsq : 0 ≤ Real.sqrt ((4 : ℝ) ^ 2 + 2 - 1 / 1 + 4 * (0 / 1) * (1 * (1 - 0 / 1) - 1)) :=
      Real.sqrt_nonneg _
    nlinarith
  have hlow1 : (1 / 100 : ℝ) < wilsonCCLower 1 1 4 := by
    simp only [wilsonCCLower, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte, Nat.cast_one]
    refine lt_max_of_lt_right ?_
    have hrad : (4 : ℝ) ^ 2 - 2 - 1 / 1 + 4 * (1 / 1) * (1 * (1 - 1 / 1) + 1) = 17 := by norm_num
    rw [hrad]
    have hsqrt : Real.sqrt 17 < 416 / 100 := by
      rw [Real.sqrt_lt' (by norm_num)]
      norm_num
    linarith
  have hfilt : (Finset.range (1 + 1)).filter
      (fun k => wilsonCCLower 1 k 4 ≤ (1 / 100 : ℝ) ∧ (1 / 100 : ℝ) ≤ wilsonCCUpper 1 k 4) =
      {0} := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
    constructor
    · rintro ⟨hk, hlo, _⟩
      have hk01 : k = 0 ∨ k = 1 := by omega
      rcases hk01 with rfl | rfl
      · rfl
      · linarith
    · rintro rfl
      exact ⟨by omega, hlow0, hup0⟩
  have hcov : wilsonCCCoverage 1 4 (1 / 100) = 99 / 100 := by
    unfold wilsonCCCoverage
    rw [hfilt]
    norm_num
  have hnom : (99 / 100 : ℝ) < nominalConfidence 4 := by
    let g : ℝ → ℝ := fun t => (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(t ^ 2) / 2)
    have hg_nonneg : ∀ t : ℝ, 0 ≤ g t := fun t => by
      dsimp only [g]; positivity
    have hg_eq : g = fun t => (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(1 / 2) * t ^ 2) := by
      funext t; dsimp only [g]; congr 2; ring
    have hg_int : Integrable g := by
      rw [hg_eq]
      exact (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).const_mul _
    have hg_total : ∫ t : ℝ, g t = 1 := by
      rw [hg_eq, integral_const_mul, integral_gaussian (1 / 2 : ℝ)]
      have hdiv : Real.pi / (1 / 2 : ℝ) = 2 * Real.pi := by ring
      rw [hdiv]
      exact inv_mul_cancel₀ (ne_of_gt (Real.sqrt_pos.mpr (by positivity)))
    have hsplit : (∫ t in Set.Ioc (-4 : ℝ) 4, g t) + (∫ t in (Set.Ioc (-4 : ℝ) 4)ᶜ, g t) = 1 := by
      rw [integral_add_compl measurableSet_Ioc hg_int, hg_total]
    have hcompl : (Set.Ioc (-4 : ℝ) 4)ᶜ = Set.Iic (-4 : ℝ) ∪ Set.Ioi (4 : ℝ) := by
      ext t; simp [Set.mem_Ioc, Set.mem_Iic, Set.mem_Ioi]; constructor <;> intro h <;>
        by_cases h1 : t ≤ -4 <;> simp_all <;> linarith
    have hdisj : Disjoint (Set.Iic (-4 : ℝ)) (Set.Ioi (4 : ℝ)) := by
      rw [Set.disjoint_left]
      intro t ht1 ht2
      simp only [Set.mem_Iic, Set.mem_Ioi] at ht1 ht2
      linarith
    have htail_eq : ∫ t in (Set.Ioc (-4 : ℝ) 4)ᶜ, g t =
        (∫ t in Set.Iic (-4 : ℝ), g t) + (∫ t in Set.Ioi (4 : ℝ), g t) := by
      rw [hcompl, setIntegral_union hdisj measurableSet_Ioi hg_int.integrableOn hg_int.integrableOn]
    have hleft_eq : ∫ t in Set.Iic (-4 : ℝ), g t = ∫ t in Set.Ioi (4 : ℝ), g t := by
      have h1 : ∫ t in Set.Iic (-4 : ℝ), g t = ∫ t in Set.Ici (4 : ℝ), g t := by
        rw [← integral_indicator measurableSet_Iic, ← integral_indicator measurableSet_Ici]
        have hcomp := Measure.integral_comp_mul_left
          (fun x : ℝ => Set.indicator (Set.Iic (-4 : ℝ)) g x) (-1 : ℝ)
        simp only [abs_neg, abs_one, inv_one, one_smul, neg_one_mul] at hcomp
        rw [← hcomp]
        congr 1
        funext t
        by_cases ht : (4 : ℝ) ≤ t
        · have hnt : -t ≤ -4 := by linarith
          simp [Set.indicator, ht, hnt, g]
        · have hnt : ¬ (-t ≤ -4) := by linarith
          simp [Set.indicator, ht, hnt]
      rw [h1, integral_Ici_eq_integral_Ioi]
    have htail_bound : ∫ t in Set.Ioi (4 : ℝ), Real.exp (-(t ^ 2) / 2) ≤ Real.exp (-8) / 4 := by
      let F : ℝ → ℝ := fun t => -Real.exp (-(t ^ 2) / 2) / 4
      let f : ℝ → ℝ := fun t => (t / 4) * Real.exp (-(t ^ 2) / 2)
      have hderiv : ∀ t ∈ Set.Ici (4 : ℝ), HasDerivAt F (f t) t := fun t _ => by
        have h1 : HasDerivAt (fun x : ℝ => -(x ^ 2) / 2) (-t) t := by
          have hp : HasDerivAt (fun x : ℝ => -(x ^ 2) / 2) (-(2 * t ^ (2 - 1)) / 2) t :=
            (hasDerivAt_pow 2 t).neg.div_const 2
          have heq : -(2 * t ^ (2 - 1)) / 2 = -t := by norm_num; ring
          rwa [heq] at hp
        have h2 : HasDerivAt (fun x : ℝ => Real.exp (-(x ^ 2) / 2))
            (Real.exp (-(t ^ 2) / 2) * (-t)) t := h1.exp
        have h3 : HasDerivAt F (-(Real.exp (-(t ^ 2) / 2) * (-t)) / 4) t :=
          h2.neg.div_const 4
        have hder : -(Real.exp (-(t ^ 2) / 2) * (-t)) / 4 = f t := by
          dsimp only [f]; ring
        rwa [hder] at h3
      have htend : Tendsto F atTop (𝓝 0) := by
        have hsq : Tendsto (fun t : ℝ => -(t ^ 2) / 2) atTop atBot := by
          have h1 : Tendsto (fun t : ℝ => t ^ 2) atTop atTop :=
            tendsto_pow_atTop (by norm_num : 2 ≠ 0)
          have h2 : Tendsto (fun t : ℝ => t ^ 2 / 2) atTop atTop :=
            h1.atTop_div_const (by norm_num)
          have hfn : (fun t : ℝ => -(t ^ 2) / 2) = fun t => -(t ^ 2 / 2) := by
            funext t; exact neg_div _ _
          rw [hfn]
          exact tendsto_neg_atTop_atBot.comp h2
        have hexp : Tendsto (fun t : ℝ => Real.exp (-(t ^ 2) / 2)) atTop (𝓝 0) :=
          Real.tendsto_exp_atBot.comp hsq
        simpa [F] using (hexp.neg.div_const 4)
      have hf_nonneg : ∀ t ∈ Set.Ioi (4 : ℝ), 0 ≤ f t := fun t ht => by
        dsimp only [f]
        have : (0 : ℝ) < t := lt_trans (by norm_num) ht
        positivity
      have hftc : ∫ t in Set.Ioi (4 : ℝ), f t = 0 - F 4 :=
        integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hf_nonneg htend
      have hF4 : 0 - F 4 = Real.exp (-8) / 4 := by
        dsimp only [F]; norm_num; ring
      have hf_int : IntegrableOn f (Set.Ioi (4 : ℝ)) :=
        integrableOn_Ioi_deriv_of_nonneg' hderiv hf_nonneg htend
      have hle : ∫ t in Set.Ioi (4 : ℝ), Real.exp (-(t ^ 2) / 2) ≤
          ∫ t in Set.Ioi (4 : ℝ), f t := by
        refine setIntegral_mono_on ?_ hf_int measurableSet_Ioi fun t ht => ?_
        · have heq2 : (fun t : ℝ => Real.exp (-(t ^ 2) / 2)) =
              fun t => Real.exp (-(1 / 2) * t ^ 2) := by
            funext t; congr 1; ring
          rw [heq2]
          exact (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).integrableOn
        · dsimp only [f]
          have ht4 : (4 : ℝ) < t := ht
          have h1 : (1 : ℝ) ≤ t / 4 := by linarith
          calc Real.exp (-(t ^ 2) / 2) = 1 * Real.exp (-(t ^ 2) / 2) := (one_mul _).symm
            _ ≤ (t / 4) * Real.exp (-(t ^ 2) / 2) :=
                mul_le_mul_of_nonneg_right h1 (le_of_lt (Real.exp_pos _))
      linarith
    have hsqrt_gt : (2 : ℝ) < Real.sqrt (2 * Real.pi) := by
      rw [Real.lt_sqrt (by norm_num)]
      have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
      linarith
    have hinv_lt : (Real.sqrt (2 * Real.pi))⁻¹ < 1 / 2 := by
      rw [one_div]
      exact inv_strictAnti₀ (by norm_num) hsqrt_gt
    have hexp8 : Real.exp (-8 : ℝ) ≤ 1 / 81 := by
      have h1 : (3 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
      have h2 : (81 : ℝ) ≤ Real.exp 8 := by
        have hp : (3 : ℝ) ^ 4 ≤ (Real.exp 2) ^ 4 := pow_le_pow_left₀ (by norm_num) h1 4
        have he : (Real.exp 2) ^ 4 = Real.exp 8 := by
          rw [← Real.exp_nat_mul]; norm_num
        linarith
      rw [Real.exp_neg, one_div]
      exact inv_anti₀ (by norm_num) h2
    have htail_small : ∫ t in (Set.Ioc (-4 : ℝ) 4)ᶜ, g t < 1 / 100 := by
      rw [htail_eq, hleft_eq]
      have hg_ioi : ∫ t in Set.Ioi (4 : ℝ), g t =
          (Real.sqrt (2 * Real.pi))⁻¹ * ∫ t in Set.Ioi (4 : ℝ), Real.exp (-(t ^ 2) / 2) :=
        integral_const_mul _ _
      rw [hg_ioi]
      have hnn : 0 ≤ ∫ t in Set.Ioi (4 : ℝ), Real.exp (-(t ^ 2) / 2) :=
        setIntegral_nonneg measurableSet_Ioi fun t _ => le_of_lt (Real.exp_pos _)
      have hstep : 2 * ((Real.sqrt (2 * Real.pi))⁻¹ *
          ∫ t in Set.Ioi (4 : ℝ), Real.exp (-(t ^ 2) / 2)) ≤
          2 * ((1 / 2) * (Real.exp (-8) / 4)) := by
        have h1 : (Real.sqrt (2 * Real.pi))⁻¹ *
            ∫ t in Set.Ioi (4 : ℝ), Real.exp (-(t ^ 2) / 2) ≤
            (1 / 2) * (Real.exp (-8) / 4) :=
          mul_le_mul (le_of_lt hinv_lt) htail_bound hnn (by norm_num)
        linarith
      linarith
    have hnom_eq : nominalConfidence 4 = ∫ t in Set.Ioc (-4 : ℝ) 4, g t := by
      unfold nominalConfidence
      exact intervalIntegral.integral_of_le (by norm_num)
    linarith
  linarith

end OMA.S_mo_65973

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_65973.main) := OMA.S_mo_65973.disproof_aux
