import OMAStatements.S_mo_255229
import Mathlib

open OMA.S_mo_255229

private lemma beta_eq_gamma_mul_div (α β : ℝ) (hα : 0 < α) (hβ : 0 < β) :
    ProbabilityTheory.beta α β = Real.Gamma α * Real.Gamma β / Real.Gamma (α + β) := by
  rw [ProbabilityTheory.beta_eq_betaIntegralReal α β hα hβ,
    Complex.betaIntegral_eq_Gamma_mul_div (α : ℂ) (β : ℂ) (by simpa) (by simpa)]
  have h : (Complex.Gamma (α : ℂ) * Complex.Gamma (β : ℂ) / Complex.Gamma ((α : ℂ) + (β : ℂ))) =
      ((Real.Gamma α * Real.Gamma β / Real.Gamma (α + β) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_add, Complex.Gamma_ofReal, Complex.Gamma_ofReal, Complex.Gamma_ofReal]
    push_cast
    rfl
  rw [h, Complex.ofReal_re]

private lemma continuousAt_real_gamma {s : ℝ} (hs : 0 < s) : ContinuousAt Real.Gamma s := by
  have h_eq : Real.Gamma = fun x : ℝ => (Complex.Gamma (x : ℂ)).re := by
    ext x
    simp [Complex.Gamma_ofReal]
  rw [h_eq]
  refine Complex.continuous_re.continuousAt.comp
    ((Complex.continuousAt_Gamma (s : ℂ) ?_).comp Complex.continuous_ofReal.continuousAt)
  intro m hm
  have hre := congrArg Complex.re hm
  simp at hre
  linarith

private lemma gamma_le_one_of_mem_Icc {x : ℝ} (hx1 : 1 ≤ x) (hx2 : x ≤ 2) : Real.Gamma x ≤ 1 := by
  have hconv := Real.convexOn_Gamma.2
    (by norm_num : (1 : ℝ) ∈ Set.Ioi 0) (by norm_num : (2 : ℝ) ∈ Set.Ioi 0)
    (by linarith : 0 ≤ 2 - x) (by linarith : 0 ≤ x - 1) (by linarith : (2 - x) + (x - 1) = 1)
  have hx_eq : (2 - x) • (1 : ℝ) + (x - 1) • (2 : ℝ) = x := by
    simp only [smul_eq_mul]
    ring
  have hG2 : Real.Gamma 2 = 1 := by
    have h2 : (2 : ℝ) = 1 + 1 := by norm_num
    rw [h2, Real.Gamma_add_one (by norm_num), Real.Gamma_one]
    norm_num
  rw [hx_eq, smul_eq_mul, smul_eq_mul, Real.Gamma_one, hG2] at hconv
  linarith

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_255229.main) := by
  intro h
  have h_spec := h (1 / 2) 2 (1 / 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let f : ℝ → ℝ := fun s =>
    (1 / ProbabilityTheory.beta (1 + s * 2) (1 + 2 * (1 - s))) *
      (1 / 2 : ℝ) ^ (s * 2) * (1 - 1 / 2 : ℝ) ^ (2 * (1 - s))
  have h_rhs : (∫ x in (0 : ℝ)..(1 / 2),
      x ^ ((1 / 2 : ℝ) * (2 : ℝ) - 1) * (1 - x) ^ ((2 : ℝ) * (1 - (1 / 2 : ℝ)))) = 3 / 8 := by
    have h_eq : (fun x : ℝ =>
        x ^ ((1 / 2 : ℝ) * (2 : ℝ) - 1) * (1 - x) ^ ((2 : ℝ) * (1 - (1 / 2 : ℝ)))) =
        fun x : ℝ => 1 - x := by
      ext x
      norm_num [Real.rpow_zero, Real.rpow_one]
    have hsub := intervalIntegral.integral_sub (μ := MeasureTheory.volume)
      (f := fun _ : ℝ => (1 : ℝ)) (g := fun x : ℝ => x)
      intervalIntegrable_const (continuous_id.intervalIntegrable (0 : ℝ) (1 / 2))
    rw [h_eq, hsub, intervalIntegral.integral_const]
    have hid : (∫ x in (0 : ℝ)..(1 / 2), x) = 1 / 8 := by
      rw [integral_id]
      norm_num
    rw [hid]
    norm_num
  have hf_eq : ∀ s ∈ Set.Icc (1 / 2 : ℝ) 1,
      f s = 6 / (4 * ((s * 2) * Real.Gamma (s * 2) * Real.Gamma (1 + 2 * (1 - s)))) := by
    intro s hs
    have hs1 : 1 / 2 ≤ s := hs.1
    have hs2 : s ≤ 1 := hs.2
    have ha : 0 < 1 + s * 2 := by linarith
    have hb : 0 < 1 + 2 * (1 - s) := by linarith
    have hpow : (1 / 2 : ℝ) ^ (s * 2) * (1 - 1 / 2 : ℝ) ^ (2 * (1 - s)) = 1 / 4 := by
      have h12 : (1 - 1 / 2 : ℝ) = 1 / 2 := by norm_num
      rw [h12, ← Real.rpow_add (by norm_num : (0 : ℝ) < 1 / 2)]
      have hexp : s * 2 + 2 * (1 - s) = 2 := by ring
      rw [hexp]
      norm_num
    have hbeta : ProbabilityTheory.beta (1 + s * 2) (1 + 2 * (1 - s)) =
        (s * 2) * Real.Gamma (s * 2) * Real.Gamma (1 + 2 * (1 - s)) / 6 := by
      rw [beta_eq_gamma_mul_div _ _ ha hb]
      have hadd : 1 + s * 2 + (1 + 2 * (1 - s)) = 4 := by ring
      have hG4 : Real.Gamma 4 = 6 := by
        have h4 : (4 : ℝ) = (3 : ℕ) + 1 := by norm_num
        rw [h4, Real.Gamma_nat_eq_factorial 3]
        norm_num
      have hG1 : Real.Gamma (1 + s * 2) = (s * 2) * Real.Gamma (s * 2) := by
        rw [add_comm 1 (s * 2), Real.Gamma_add_one (by linarith)]
      rw [hadd, hG4, hG1]
    dsimp only [f]
    rw [mul_assoc, hpow, hbeta]
    ring
  have hf_cont : ContinuousOn f (Set.Icc (1 / 2 : ℝ) 1) := by
    have h_aux : ContinuousOn
        (fun s : ℝ => 6 / (4 * ((s * 2) * Real.Gamma (s * 2) * Real.Gamma (1 + 2 * (1 - s)))))
        (Set.Icc (1 / 2 : ℝ) 1) := by
      intro s hs
      have hs1 : 1 / 2 ≤ s := hs.1
      have hs2 : s ≤ 1 := hs.2
      have hG1 : ContinuousAt (fun x : ℝ => Real.Gamma (x * 2)) s :=
        (continuousAt_real_gamma (by linarith)).comp (continuousAt_id.mul continuousAt_const)
      have hG2 : ContinuousAt (fun x : ℝ => Real.Gamma (1 + 2 * (1 - x))) s :=
        (continuousAt_real_gamma (by linarith)).comp
          (continuousAt_const.add (continuousAt_const.mul (continuousAt_const.sub continuousAt_id)))
      have hden : 4 * ((s * 2) * Real.Gamma (s * 2) * Real.Gamma (1 + 2 * (1 - s))) ≠ 0 := by
        have h1 : 0 < Real.Gamma (s * 2) := Real.Gamma_pos_of_pos (by linarith)
        have h2 : 0 < Real.Gamma (1 + 2 * (1 - s)) := Real.Gamma_pos_of_pos (by linarith)
        positivity
      exact ContinuousAt.continuousWithinAt
        (continuousAt_const.div
          (continuousAt_const.mul ((continuousAt_id.mul continuousAt_const |>.mul hG1).mul hG2)) hden)
    exact h_aux.congr hf_eq
  have hf_int1 : IntervalIntegrable f MeasureTheory.volume (1 / 2) (3 / 4) :=
    (hf_cont.mono (fun _ hx => ⟨hx.1, by linarith [hx.2]⟩)).intervalIntegrable_of_Icc (by norm_num)
  have hf_int2 : IntervalIntegrable f MeasureTheory.volume (3 / 4) 1 :=
    (hf_cont.mono (fun _ hx => ⟨by linarith [hx.1], hx.2⟩)).intervalIntegrable_of_Icc (by norm_num)
  have h_low1 : (1 / 4 : ℝ) ≤ ∫ s in (1 / 2 : ℝ)..(3 / 4), f s := by
    have h_const : (1 / 4 : ℝ) = ∫ _ in (1 / 2 : ℝ)..(3 / 4), (1 : ℝ) := by
      rw [intervalIntegral.integral_const]
      norm_num
    rw [h_const]
    refine intervalIntegral.integral_mono_on (by norm_num) intervalIntegrable_const hf_int1 ?_
    intro s hs
    have hs1 : 1 / 2 ≤ s := hs.1
    have hs2 : s ≤ 3 / 4 := hs.2
    rw [hf_eq s ⟨hs1, by linarith⟩]
    have hG1_le : Real.Gamma (s * 2) ≤ 1 := gamma_le_one_of_mem_Icc (by linarith) (by linarith)
    have hG2_le : Real.Gamma (1 + 2 * (1 - s)) ≤ 1 :=
      gamma_le_one_of_mem_Icc (by linarith) (by linarith)
    have hG1_pos : 0 < Real.Gamma (s * 2) := Real.Gamma_pos_of_pos (by linarith)
    have hG2_pos : 0 < Real.Gamma (1 + 2 * (1 - s)) := Real.Gamma_pos_of_pos (by linarith)
    have hden_pos : 0 < 4 * ((s * 2) * Real.Gamma (s * 2) * Real.Gamma (1 + 2 * (1 - s))) := by
      positivity
    rw [le_div_iff₀ hden_pos]
    have hmul : (s * 2) * Real.Gamma (s * 2) * Real.Gamma (1 + 2 * (1 - s)) ≤ 3 / 2 := by
      calc (s * 2) * Real.Gamma (s * 2) * Real.Gamma (1 + 2 * (1 - s))
          ≤ (s * 2) * 1 * 1 := by gcongr
        _ ≤ 3 / 2 := by linarith
    linarith
  have h_low2 : (3 / 16 : ℝ) ≤ ∫ s in (3 / 4 : ℝ)..1, f s := by
    have h_const : (3 / 16 : ℝ) = ∫ _ in (3 / 4 : ℝ)..1, (3 / 4 : ℝ) := by
      rw [intervalIntegral.integral_const]
      norm_num
    rw [h_const]
    refine intervalIntegral.integral_mono_on (by norm_num) intervalIntegrable_const hf_int2 ?_
    intro s hs
    have hs1 : 3 / 4 ≤ s := hs.1
    have hs2 : s ≤ 1 := hs.2
    rw [hf_eq s ⟨by linarith, hs2⟩]
    have hG1_le : Real.Gamma (s * 2) ≤ 1 := gamma_le_one_of_mem_Icc (by linarith) (by linarith)
    have hG2_le : Real.Gamma (1 + 2 * (1 - s)) ≤ 1 :=
      gamma_le_one_of_mem_Icc (by linarith) (by linarith)
    have hG1_pos : 0 < Real.Gamma (s * 2) := Real.Gamma_pos_of_pos (by linarith)
    have hG2_pos : 0 < Real.Gamma (1 + 2 * (1 - s)) := Real.Gamma_pos_of_pos (by linarith)
    have hden_pos : 0 < 4 * ((s * 2) * Real.Gamma (s * 2) * Real.Gamma (1 + 2 * (1 - s))) := by
      positivity
    rw [le_div_iff₀ hden_pos]
    have hmul : (s * 2) * Real.Gamma (s * 2) * Real.Gamma (1 + 2 * (1 - s)) ≤ 2 := by
      calc (s * 2) * Real.Gamma (s * 2) * Real.Gamma (1 + 2 * (1 - s))
          ≤ (s * 2) * 1 * 1 := by gcongr
        _ ≤ 2 := by linarith
    linarith
  have h_lhs : (7 / 16 : ℝ) ≤ ∫ s in (1 / 2 : ℝ)..1, f s := by
    rw [← intervalIntegral.integral_add_adjacent_intervals hf_int1 hf_int2]
    linarith
  have h_eq' : (∫ s in (1 / 2 : ℝ)..1, f s) = 3 / 8 := h_spec.trans h_rhs
  linarith
