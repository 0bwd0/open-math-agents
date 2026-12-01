import OMAStatements.S_mo_356870
import Mathlib

/-!
# MathOverflow 356870: no dimension-uniform Fourier decay for probability measures on the ball

For a probability measure `μ` on the unit ball of `ℝᵈ`, `∑ᵢ E[xᵢ²] = E‖x‖² ≤ 1`, so some coordinate
has `E[xᵢ²] ≤ 1/d`. At `ω = √d eᵢ` (so `‖ω‖ = √d`),
`Re μ̂(ω) = E cos(√d xᵢ) ≥ 1 - (d/2) E[xᵢ²] ≥ 1/2`.
Each of the three proposed decay alternatives forces `|μ̂(ω)| < 1/2` at some frequency of norm `√d`
for `d` large (the radii `0`, `K log d` and `R d ≤ d^{1/2}` are all at most `√d` eventually), a
contradiction. This is the obstruction in the answer.
-/

open MeasureTheory Filter OMA.S_mo_356870
open scoped RealInnerProductSpace InnerProductSpace

namespace OMA.MO356870

lemma core (d : ℕ) (hd : 1 ≤ d) (μ : Measure (Vec d)) [IsProbabilityMeasure μ]
    (hsupp : ∀ᵐ x ∂μ, ‖x‖ ≤ 1) :
    ∃ ω : Vec d, ‖ω‖ = Real.sqrt d ∧ 1 / 2 ≤ ‖charFun μ ω‖ := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hcont : ∀ i : Fin d, Continuous fun x : Vec d => x i := fun i => PiLp.continuous_apply 2 _ i
  have hbound : ∀ i : Fin d, ∀ᵐ x ∂μ, (x i) ^ 2 ≤ 1 := by
    intro i
    filter_upwards [hsupp] with x hx
    have h1 := EuclideanSpace.real_norm_sq_eq x
    have h2 : (x i) ^ 2 ≤ ∑ j, (x j) ^ 2 :=
      Finset.single_le_sum (f := fun j => (x j) ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
    have h3 : ‖x‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) hx
    linarith
  have hint : ∀ i : Fin d, Integrable (fun x : Vec d => (x i) ^ 2) μ := by
    intro i
    refine Integrable.mono' (integrable_const (1 : ℝ)) ((hcont i).pow 2).aestronglyMeasurable ?_
    filter_upwards [hbound i] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact hx
  have hsum : ∑ i, ∫ x, (x i) ^ 2 ∂μ ≤ 1 := by
    rw [← integral_finsetSum _ (fun i _ => hint i)]
    calc ∫ x, ∑ i, (x i) ^ 2 ∂μ ≤ ∫ _x, (1 : ℝ) ∂μ := by
          apply integral_mono_ae (integrable_finsetSum _ (fun i _ => hint i)) (integrable_const _)
          filter_upwards [hsupp] with x hx
          rw [← EuclideanSpace.real_norm_sq_eq x]
          exact pow_le_one₀ (norm_nonneg _) hx
      _ = 1 := by simp
  obtain ⟨i, hi⟩ : ∃ i : Fin d, ∫ x, (x i) ^ 2 ∂μ ≤ 1 / d := by
    by_contra h
    push Not at h
    have := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun i _ => h i)
    have hd' : (0 : ℝ) < d := by exact_mod_cast hd
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
    rw [mul_one_div_cancel hd'.ne'] at this
    linarith
  set s : ℝ := Real.sqrt d with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs2 : s ^ 2 = d := Real.sq_sqrt (Nat.cast_nonneg d)
  refine ⟨EuclideanSpace.single i s, by simp [abs_of_nonneg hs0], ?_⟩
  have hinner : ∀ x : Vec d, ⟪x, EuclideanSpace.single i s⟫_ℝ = s * x i := by
    intro x; rw [EuclideanSpace.inner_single_right]; simp
  have hexpint : Integrable (fun x : Vec d => Complex.exp (⟪x, EuclideanSpace.single i s⟫_ℝ * Complex.I)) μ := by
    refine Integrable.mono' (integrable_const (1 : ℝ)) ?_ ?_
    · exact (Continuous.cexp ((Complex.continuous_ofReal.comp
        (continuous_id.inner continuous_const)).mul continuous_const)).aestronglyMeasurable
    · exact ae_of_all _ fun x => by rw [Complex.norm_exp_ofReal_mul_I]
  have hre : (charFun μ (EuclideanSpace.single i s)).re = ∫ x, Real.cos (s * x i) ∂μ := by
    rw [charFun_apply]
    show (RCLike.re : ℂ →+ ℝ) _ = _
    rw [← integral_re hexpint]
    congr 1
    funext x
    rw [RCLike.re_to_complex, Complex.exp_ofReal_mul_I_re, hinner]
  have hcosint : Integrable (fun x : Vec d => Real.cos (s * x i)) μ := by
    refine Integrable.mono' (integrable_const (1 : ℝ))
      (Real.continuous_cos.comp (continuous_const.mul (hcont i))).aestronglyMeasurable ?_
    exact ae_of_all _ fun x => Real.abs_cos_le_one _
  have hlow : ∫ x, (1 - (d : ℝ) / 2 * (x i) ^ 2) ∂μ ≤ ∫ x, Real.cos (s * x i) ∂μ := by
    apply integral_mono ((integrable_const _).sub ((hint i).const_mul _)) hcosint
    intro x
    have := Real.one_sub_sq_div_two_le_cos (x := s * x i)
    rw [mul_pow, hs2] at this
    simp only [Pi.sub_apply]
    linarith
  have hval : ∫ x, (1 - (d : ℝ) / 2 * (x i) ^ 2) ∂μ = 1 - (d : ℝ) / 2 * ∫ x, (x i) ^ 2 ∂μ := by
    rw [integral_sub (integrable_const _) ((hint i).const_mul _), integral_const_mul]
    simp
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have key : (1 : ℝ) / 2 ≤ 1 - (d : ℝ) / 2 * ∫ x, (x i) ^ 2 ∂μ := by
    have : (d : ℝ) / 2 * ∫ x, (x i) ^ 2 ∂μ ≤ (d : ℝ) / 2 * (1 / d) :=
      mul_le_mul_of_nonneg_left hi (by positivity)
    have e : (d : ℝ) / 2 * (1 / d) = 1 / 2 := by field_simp
    linarith
  calc (1 : ℝ) / 2 ≤ (charFun μ (EuclideanSpace.single i s)).re := by
        rw [hre]; linarith
    _ ≤ ‖charFun μ (EuclideanSpace.single i s)‖ := Complex.re_le_norm _

lemma bound_small (C : ℝ) (hC : 0 < C) :
    ∃ T : ℝ, 0 ≤ T ∧ ∀ s : ℝ, T ≤ s → StretchedExponential C s < 1 / 2 := by
  set L : ℝ := max 1 (Real.log (2 * C) + 1) with hL
  have hL1 : 1 ≤ L := le_max_left _ _
  have hL0 : 0 ≤ L := by linarith
  refine ⟨L ^ (100 / 99 : ℝ), Real.rpow_nonneg hL0 _, fun s hs => ?_⟩
  have hT : (L ^ (100 / 99 : ℝ)) ^ (99 / 100 : ℝ) = L := by
    rw [← Real.rpow_mul hL0]; norm_num
  have hsL : L ≤ s ^ (99 / 100 : ℝ) := by
    rw [← hT]
    exact Real.rpow_le_rpow (Real.rpow_nonneg hL0 _) hs (by norm_num)
  unfold StretchedExponential
  have h1 : Real.exp (-(s ^ (99 / 100 : ℝ))) ≤ Real.exp (-(Real.log (2 * C) + 1)) := by
    apply Real.exp_le_exp.mpr
    have := le_max_right 1 (Real.log (2 * C) + 1)
    linarith
  have h2 : Real.exp (-(Real.log (2 * C) + 1)) = (2 * C)⁻¹ * Real.exp (-1) := by
    rw [neg_add, Real.exp_add, Real.exp_neg, Real.exp_log (by positivity)]
  have h3 : Real.exp (-1) < 1 := by
    have := Real.exp_lt_exp.mpr (show (-1 : ℝ) < 0 by norm_num)
    rwa [Real.exp_zero] at this
  calc C * Real.exp (-(s ^ (99 / 100 : ℝ))) ≤ C * ((2 * C)⁻¹ * Real.exp (-1)) := by
        rw [← h2]; exact mul_le_mul_of_nonneg_left h1 hC.le
    _ = Real.exp (-1) / 2 := by field_simp
    _ < 1 / 2 := by linarith

lemma sqrt_large {T : ℝ} (hT : 0 ≤ T) {x : ℝ} (h : T ^ 2 ≤ x) : T ≤ Real.sqrt x := by
  calc T = Real.sqrt (T ^ 2) := (Real.sqrt_sq hT).symm
    _ ≤ Real.sqrt x := Real.sqrt_le_sqrt h

end OMA.MO356870

open OMA.MO356870

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_356870.main) := by
  intro h
  rcases h with ⟨D, μ, C, hC, hU, hB⟩ | ⟨D, μ, C, K, hC, hK, hU, hB⟩ | ⟨D, μ, R, hU, hR, hRe, hB⟩
  · obtain ⟨T, hT0, hT⟩ := bound_small C hC
    set d : ℕ := max (max D 1) ⌈T ^ 2⌉₊ with hd
    have hdD : D ≤ d := le_trans (le_max_left _ _) (le_max_left _ _)
    have hd1 : 1 ≤ d := le_trans (le_max_right _ _) (le_max_left _ _)
    have hdT : T ^ 2 ≤ (d : ℝ) :=
      le_trans (Nat.le_ceil _) (by exact_mod_cast le_max_right _ _)
    obtain ⟨hP, hS⟩ := hU d hdD
    obtain ⟨ω, hω, hlow⟩ := core d hd1 (μ d) hS
    have := hB d hdD ω (norm_nonneg _)
    rw [hω] at this
    have := hT _ (sqrt_large hT0 hdT)
    linarith
  · obtain ⟨T, hT0, hT⟩ := bound_small C hC
    set M : ℝ := ((4 * K) ^ 2) ^ 2 with hM
    set d : ℕ := max (max D 1) (max ⌈T ^ 2⌉₊ ⌈M⌉₊) with hd
    have hdD : D ≤ d := le_trans (le_max_left _ _) (le_max_left _ _)
    have hd1 : 1 ≤ d := le_trans (le_max_right _ _) (le_max_left _ _)
    have hdT : T ^ 2 ≤ (d : ℝ) := le_trans (Nat.le_ceil _)
      (by exact_mod_cast le_trans (le_max_left _ _) (le_max_right _ _))
    have hdM : M ≤ (d : ℝ) := le_trans (Nat.le_ceil _)
      (by exact_mod_cast le_trans (le_max_right _ _) (le_max_right _ _))
    obtain ⟨hP, hS⟩ := hU d hdD
    obtain ⟨ω, hω, hlow⟩ := core d hd1 (μ d) hS
    have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd1
    -- radius bound: K log d ≤ √d
    set a : ℝ := Real.sqrt (Real.sqrt d) with ha
    have ha0 : 0 < a := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (by linarith))
    have ha2 : a ^ 2 = Real.sqrt d := Real.sq_sqrt (Real.sqrt_nonneg _)
    have ha4 : a ^ 4 = d := by
      rw [show a ^ 4 = (a ^ 2) ^ 2 by ring, ha2, Real.sq_sqrt (by linarith)]
    have h4K : 4 * K ≤ a := by
      apply sqrt_large (by positivity)
      apply sqrt_large (by positivity)
      exact hdM
    have hlog : Real.log d = 4 * Real.log a := by
      rw [← ha4, Real.log_pow]; push_cast; ring
    have hloga := Real.log_le_sub_one_of_pos ha0
    have hrad : K * Real.log d ≤ ‖ω‖ := by
      rw [hω, hlog, ← ha2]
      nlinarith
    have := hB d hdD ω hrad
    rw [hω] at this
    have := hT _ (sqrt_large hT0 hdT)
    linarith
  · obtain ⟨C, hC, hB1⟩ := hB 1 one_pos
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hRe (1 / 2) (by norm_num))
    set T : ℝ := 2 * C + 1 with hT
    have hT0 : 0 ≤ T := by linarith
    set d : ℕ := max (max D 1) (max N ⌈T ^ 2⌉₊) with hd
    have hdD : D ≤ d := le_trans (le_max_left _ _) (le_max_left _ _)
    have hd1 : 1 ≤ d := le_trans (le_max_right _ _) (le_max_left _ _)
    have hdN : N ≤ d := le_trans (le_max_left _ _) (le_max_right _ _)
    have hdT : T ^ 2 ≤ (d : ℝ) := le_trans (Nat.le_ceil _)
      (by exact_mod_cast le_trans (le_max_right _ _) (le_max_right _ _))
    obtain ⟨hP, hS⟩ := hU d hdD
    obtain ⟨ω, hω, hlow⟩ := core d hd1 (μ d) hS
    have hRd := hN d hdN
    rw [← Real.sqrt_eq_rpow] at hRd
    have := hB1 d hdD ω (by rw [hω]; exact hRd)
    rw [hω] at this
    simp only [pow_one] at this
    have hsq := sqrt_large hT0 hdT
    have hpos : 0 < Real.sqrt d := by linarith
    have : C / Real.sqrt d < 1 / 2 := by
      rw [div_lt_iff₀ hpos]; linarith
    linarith
