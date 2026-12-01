import OMAStatements.S_mo_186083
import Mathlib

open MeasureTheory Set

theorem OMA.solution : type_of% @OMA.S_mo_186083.main := by
  intro ε φ hε hφ_cont hφ_nonneg hI_pos
  set I : ℝ := ∫ y in (-ε)..ε, φ y with hI_def
  have hne : (Icc (-ε) ε).Nonempty := ⟨0, by constructor <;> linarith⟩
  obtain ⟨y₀, _, hmax⟩ := isCompact_Icc.exists_isMaxOn hne hφ_cont.continuousOn
  set M : ℝ := max (φ y₀) 1 with hM_def
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hφ_le_M : ∀ y ∈ Icc (-ε) ε, φ y ≤ M := fun y hy =>
    le_trans (hmax hy) (le_max_left _ _)
  set δ : ℝ := min (ε / 2) (I / (8 * M)) with hδ_def
  have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
  have hδ_le_half : δ ≤ ε / 2 := min_le_left _ _
  have hδ_le_I : δ ≤ I / (8 * M) := min_le_right _ _
  have h4Mδ : 4 * M * δ ≤ I / 2 := by
    have h8 : δ * (8 * M) ≤ I := (le_div_iff₀ (by positivity)).mp hδ_le_I
    linarith
  let g : ℝ → ℝ := fun x => 1 / 4 + 3 / 4 * min 1 (max 0 ((|x| - 3 * ε) / ε))
  let h : ℝ → ℝ := fun x => 2 * max 0 (1 - |x| / δ)
  let f : ℝ → ℝ := fun x => g x + h x
  have hg_cont : Continuous g := by fun_prop
  have hh_cont : Continuous h := by fun_prop
  have hf_cont : Continuous f := hg_cont.add hh_cont
  have hg_ge : ∀ x : ℝ, 1 / 4 ≤ g x := by
    intro x
    have h0 : (0 : ℝ) ≤ min 1 (max 0 ((|x| - 3 * ε) / ε)) :=
      le_min zero_le_one (le_max_left _ _)
    dsimp only [g]
    linarith
  have hg_le : ∀ x : ℝ, g x ≤ 1 := by
    intro x
    have h1 : min 1 (max 0 ((|x| - 3 * ε) / ε)) ≤ 1 := min_le_left _ _
    dsimp only [g]
    linarith
  have hg_inner : ∀ x : ℝ, |x| ≤ 3 * ε → g x = 1 / 4 := by
    intro x hx
    have hle : (|x| - 3 * ε) / ε ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hε.le
    dsimp only [g]
    rw [max_eq_left hle, min_eq_right zero_le_one]
    ring
  have hg_outer : ∀ x : ℝ, 4 * ε ≤ |x| → g x = 1 := by
    intro x hx
    have hge : 1 ≤ (|x| - 3 * ε) / ε := by
      rw [one_le_div hε]
      linarith
    dsimp only [g]
    rw [max_eq_right (le_trans zero_le_one hge), min_eq_left hge]
    ring
  have hh_nonneg : ∀ x : ℝ, 0 ≤ h x := by
    intro x
    dsimp only [h]
    have : (0 : ℝ) ≤ max 0 (1 - |x| / δ) := le_max_left _ _
    linarith
  have hh_le : ∀ x : ℝ, h x ≤ 2 := by
    intro x
    dsimp only [h]
    have h1 : 1 - |x| / δ ≤ 1 := by
      have : 0 ≤ |x| / δ := div_nonneg (abs_nonneg x) hδ_pos.le
      linarith
    have : max 0 (1 - |x| / δ) ≤ 1 := max_le zero_le_one h1
    linarith
  have hh_zero : ∀ x : ℝ, δ ≤ |x| → h x = 0 := by
    intro x hx
    dsimp only [h]
    have h1 : 1 ≤ |x| / δ := (one_le_div hδ_pos).mpr hx
    rw [max_eq_left (by linarith)]
    ring
  have hf_pos : ∀ x : ℝ, 0 < f x := fun x => by
    have := hg_ge x
    have := hh_nonneg x
    dsimp only [f]
    linarith
  have hf_symm : ∀ x : ℝ, f (-x) = f x := fun x => by
    dsimp only [f, g, h]
    rw [abs_neg]
  have hf_0 : f 0 = 9 / 4 := by
    have hg0 : g 0 = 1 / 4 := hg_inner 0 (by simp; linarith)
    have hh0 : h 0 = 2 := by
      dsimp only [h]
      simp
    dsimp only [f]
    linarith
  have hf_max : ∀ x : ℝ, x ≠ 0 → f x < f 0 := by
    intro x hx
    rw [hf_0]
    by_cases hxd : |x| < δ
    · have hgx : g x = 1 / 4 := hg_inner x (by linarith)
      have hpos : 0 < |x| / δ := div_pos (abs_pos.mpr hx) hδ_pos
      have hhx : h x < 2 := by
        dsimp only [h]
        have : max 0 (1 - |x| / δ) < 1 := max_lt zero_lt_one (by linarith)
        linarith
      dsimp only [f]
      linarith
    · push Not at hxd
      have hhx : h x = 0 := hh_zero x hxd
      have hgx : g x ≤ 1 := hg_le x
      dsimp only [f]
      linarith
  have hF_eq_I : ∀ x : ℝ, 5 * ε ≤ x → (∫ y in (-ε)..ε, φ y * f (x - y)) = I := by
    intro x hx
    rw [hI_def]
    apply intervalIntegral.integral_congr
    intro y hy
    rw [uIcc_of_le (by linarith)] at hy
    have hxy : 4 * ε ≤ |x - y| := by
      have : 4 * ε ≤ x - y := by linarith [hy.1, hy.2]
      exact le_trans this (le_abs_self _)
    have hgx : g (x - y) = 1 := hg_outer (x - y) hxy
    have hhx : h (x - y) = 0 := hh_zero (x - y) (by linarith)
    change φ y * (g (x - y) + h (x - y)) = φ y
    rw [hgx, hhx]
    ring
  have hF_le_I : ∀ x : ℝ, (∫ y in (-ε)..ε, φ y * f (x - y)) ≤ I := by
    intro x
    by_cases hx : 2 * ε ≤ |x|
    · rw [hI_def]
      apply intervalIntegral.integral_mono_on (by linarith)
      · exact (hφ_cont.mul (hf_cont.comp (continuous_const.sub continuous_id))).intervalIntegrable _ _
      · exact hφ_cont.intervalIntegrable _ _
      · intro y hy
        have habsy : |y| ≤ ε := abs_le.mpr hy
        have hxy : ε ≤ |x - y| := by
          have := abs_sub_abs_le_abs_sub x y
          linarith
        have hhx : h (x - y) = 0 := hh_zero (x - y) (by linarith)
        have hfx : f (x - y) ≤ 1 := by
          dsimp only [f]
          linarith [hg_le (x - y)]
        have hφy : 0 ≤ φ y := hφ_nonneg y hy
        nlinarith
    · push Not at hx
      have hcongr : (∫ y in (-ε)..ε, φ y * f (x - y)) =
          (∫ y in (-ε)..ε, (1 / 4 * φ y + φ y * h (x - y))) := by
        apply intervalIntegral.integral_congr
        intro y hy
        rw [uIcc_of_le (by linarith)] at hy
        have habsy : |y| ≤ ε := abs_le.mpr hy
        have hxy : |x - y| ≤ 3 * ε := by
          have := abs_sub x y
          linarith
        have hgx : g (x - y) = 1 / 4 := hg_inner (x - y) hxy
        change φ y * (g (x - y) + h (x - y)) = 1 / 4 * φ y + φ y * h (x - y)
        rw [hgx]
        ring
      have hi1 : IntervalIntegrable (fun y => (1 / 4 : ℝ) * φ y) volume (-ε) ε :=
        (continuous_const.mul hφ_cont).intervalIntegrable _ _
      have hi2 : IntervalIntegrable (fun y => φ y * h (x - y)) volume (-ε) ε :=
        (hφ_cont.mul (hh_cont.comp (continuous_const.sub continuous_id))).intervalIntegrable _ _
      rw [hcongr, intervalIntegral.integral_add hi1 hi2,
        intervalIntegral.integral_const_mul, ← hI_def]
      have htail : (∫ y in (-ε)..ε, φ y * h (x - y)) ≤ 4 * M * δ := by
        rw [intervalIntegral.integral_of_le (by linarith)]
        set s : Set ℝ := Icc (x - δ) (x + δ)
        set ψ : ℝ → ℝ := s.indicator (fun _ => 2 * M)
        have hψ_int : Integrable ψ volume := by
          rw [integrable_indicator_iff measurableSet_Icc]
          exact integrableOn_const (by simp [Real.volume_Icc])
        have hψ_nonneg : 0 ≤ᵐ[volume] ψ := by
          filter_upwards with y
          dsimp only [ψ]
          by_cases hy : y ∈ s
          · rw [indicator_of_mem hy]; positivity
          · rw [indicator_of_notMem hy]; exact le_rfl
        have hle_ψ : ∀ y ∈ Ioc (-ε) ε, φ y * h (x - y) ≤ ψ y := by
          intro y hy
          have hy' : y ∈ Icc (-ε) ε := ⟨hy.1.le, hy.2⟩
          dsimp only [ψ]
          by_cases hys : y ∈ s
          · rw [indicator_of_mem hys]
            have h1 : φ y ≤ M := hφ_le_M y hy'
            have h2 : 0 ≤ φ y := hφ_nonneg y hy'
            have h3 : h (x - y) ≤ 2 := hh_le (x - y)
            have h4 : 0 ≤ h (x - y) := hh_nonneg (x - y)
            nlinarith
          · rw [indicator_of_notMem hys]
            have hxy : δ ≤ |x - y| := by
              rw [le_abs]
              by_contra hcon
              push Not at hcon
              exact hys ⟨by linarith, by linarith⟩
            rw [hh_zero (x - y) hxy, mul_zero]
        have h_int_on : IntegrableOn (fun y => φ y * h (x - y)) (Ioc (-ε) ε) volume :=
          (hφ_cont.mul (hh_cont.comp (continuous_const.sub continuous_id))).integrableOn_Ioc
        calc
          (∫ y in Ioc (-ε) ε, φ y * h (x - y))
              ≤ ∫ y in Ioc (-ε) ε, ψ y :=
                setIntegral_mono_on h_int_on hψ_int.integrableOn measurableSet_Ioc hle_ψ
          _ ≤ ∫ y, ψ y := setIntegral_le_integral hψ_int hψ_nonneg
          _ = volume.real s • (2 * M) := integral_indicator_const (2 * M) measurableSet_Icc
          _ = 4 * M * δ := by
                rw [Real.volume_real_Icc_of_le (by linarith), smul_eq_mul]
                ring
      linarith
  refine ⟨f, hf_cont, hf_pos, hf_symm, hf_max, ?_⟩
  rintro ⟨x₀, _, huniq⟩
  have h5 : 5 * ε = x₀ := huniq (5 * ε) (fun x => by rw [hF_eq_I (5 * ε) (by linarith)]; exact hF_le_I x)
  have h6 : 6 * ε = x₀ := huniq (6 * ε) (fun x => by rw [hF_eq_I (6 * ε) (by linarith)]; exact hF_le_I x)
  linarith
