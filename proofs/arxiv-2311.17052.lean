import OMAStatements.S_arxiv_2311_17052
import Mathlib

open OMA.S_arxiv_2311_17052 MeasureTheory Filter Topology

private lemma L_neg_eq {ζ : ℝ} (hζ : ζ < 1) : L (-ζ) = 1 / (1 - ζ) := by
  unfold L
  have ha : 0 < 1 - ζ := by linarith
  let F : ℝ → ℝ := fun x => -(1 - ζ)⁻¹ * Real.exp (-(1 - ζ) * x)
  have hderiv : ∀ x ∈ Set.Ici (0 : ℝ),
      HasDerivAt F (Real.exp (-(-ζ) * x) * Real.exp (-x)) x := by
    intro x _
    have h1 : HasDerivAt (fun s : ℝ => -(1 - ζ) * s) (-(1 - ζ)) x := by
      simpa using (hasDerivAt_id x).const_mul (-(1 - ζ))
    have h2 : HasDerivAt (fun s : ℝ => Real.exp (-(1 - ζ) * s))
        (Real.exp (-(1 - ζ) * x) * (-(1 - ζ))) x := by
      simpa [mul_assoc] using h1.exp
    have h3 : HasDerivAt F (-(1 - ζ)⁻¹ * (Real.exp (-(1 - ζ) * x) * (-(1 - ζ)))) x :=
      h2.const_mul (-(1 - ζ)⁻¹)
    convert h3 using 1
    rw [← Real.exp_add]
    have harg : -(-ζ) * x + -x = -(1 - ζ) * x := by ring
    rw [harg]
    field_simp [ha.ne']
  have hnonneg : ∀ x ∈ Set.Ioi (0 : ℝ), 0 ≤ Real.exp (-(-ζ) * x) * Real.exp (-x) := fun x _ =>
    mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
  have htend : Tendsto F atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ => -(1 - ζ) * x) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (by linarith) tendsto_id
    simpa [F] using (Real.tendsto_exp_atBot.comp h1).const_mul (-(1 - ζ)⁻¹)
  have hint := integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hnonneg htend
  rw [hint]
  simp only [F, mul_zero, Real.exp_zero, mul_one, zero_sub, neg_neg, one_div]

private lemma v_eq_formula {lam ζ : ℝ} (hζ0 : 0 < ζ) (hζ1 : ζ < 1) :
    v lam ζ = lam / (1 - ζ) + 1 / ζ := by
  unfold v
  rw [L_neg_eq hζ1]
  have h1ζ : 1 - ζ ≠ 0 := by linarith
  field_simp [hζ0.ne', h1ζ]
  ring

theorem OMA.solution : type_of% @OMA.S_arxiv_2311_17052.main := by
  intro lam hlam
  have hsq : Real.sqrt lam ^ 2 = lam := Real.sq_sqrt hlam.le
  have hsqrt_pos : 0 < Real.sqrt lam := Real.sqrt_pos.mpr hlam
  have h1s_pos : 0 < 1 + Real.sqrt lam := by linarith
  let ζstar : ℝ := 1 / (1 + Real.sqrt lam)
  have hζstar_pos : 0 < ζstar := div_pos one_pos h1s_pos
  have hζstar_lt1 : ζstar < 1 := by
    dsimp only [ζstar]
    rw [div_lt_one h1s_pos]
    linarith
  have hv_form : ∀ ζ ∈ Set.Ioo (0 : ℝ) 1, v lam ζ = lam / (1 - ζ) + 1 / ζ :=
    fun ζ hζ => v_eq_formula hζ.1 hζ.2
  have hv_diff : ∀ ζ ∈ Set.Ioo (0 : ℝ) 1,
      v lam ζ - (1 + Real.sqrt lam) ^ 2 =
        ((1 + Real.sqrt lam) * ζ - 1) ^ 2 / (ζ * (1 - ζ)) := by
    intro ζ hζ
    rw [hv_form ζ hζ]
    have hζ0 : ζ ≠ 0 := hζ.1.ne'
    have h1ζ : 1 - ζ ≠ 0 := by linarith [hζ.2]
    field_simp [hζ0, h1ζ]
    rw [← hsq]
    ring
  have hv_ge : ∀ ζ ∈ Set.Ioo (0 : ℝ) 1, (1 + Real.sqrt lam) ^ 2 ≤ v lam ζ := by
    intro ζ hζ
    have hden : 0 < ζ * (1 - ζ) := mul_pos hζ.1 (by linarith [hζ.2])
    have hnn : 0 ≤ ((1 + Real.sqrt lam) * ζ - 1) ^ 2 / (ζ * (1 - ζ)) :=
      div_nonneg (sq_nonneg _) hden.le
    linarith [hv_diff ζ hζ]
  have hv_at_star : v lam ζstar = (1 + Real.sqrt lam) ^ 2 := by
    have hd := hv_diff ζstar ⟨hζstar_pos, hζstar_lt1⟩
    have hnum : (1 + Real.sqrt lam) * ζstar - 1 = 0 := by
      dsimp only [ζstar]
      field_simp [h1s_pos.ne']
      ring
    rw [hnum, zero_pow (by norm_num), zero_div] at hd
    linarith
  refine ⟨hv_form, ?_, ?_, ?_⟩
  · refine ⟨⟨ζstar, ⟨hζstar_pos, hζstar_lt1⟩, hv_at_star⟩, ?_⟩
    rintro y ⟨ζ, hζ, rfl⟩
    exact hv_ge ζ hζ
  · intro ζ hζ
    have hden : 0 < ζ * (1 - ζ) := mul_pos hζ.1 (by linarith [hζ.2])
    constructor
    · intro heq
      have h0 := hv_diff ζ hζ
      rw [heq, sub_self] at h0
      have hsq0 : ((1 + Real.sqrt lam) * ζ - 1) ^ 2 = 0 := by
        exact (div_eq_zero_iff.mp h0.symm).resolve_right hden.ne'
      have hlin : (1 + Real.sqrt lam) * ζ - 1 = 0 := sq_eq_zero_iff.mp hsq0
      field_simp [h1s_pos.ne']
      linarith
    · intro heq
      rw [heq]
      exact hv_at_star
  · intro w hw
    have hw_pos : 0 < w := lt_of_lt_of_le (by positivity) hw
    let D : ℝ := (1 + w - lam) ^ 2 - 4 * w
    have hD_fac : D = (w - (1 + Real.sqrt lam) ^ 2) * (w - (1 - Real.sqrt lam) ^ 2) := by
      dsimp only [D]
      rw [← hsq]
      ring
    have h1m_le : (1 - Real.sqrt lam) ^ 2 ≤ (1 + Real.sqrt lam) ^ 2 := by nlinarith
    have hD_nn : 0 ≤ D := by
      rw [hD_fac]
      exact mul_nonneg (by linarith) (by linarith)
    have hB_pos : 0 < 1 + w - lam := by nlinarith [hsq]
    have hsqrtD_lt : Real.sqrt D < 1 + w - lam := by
      have hD_lt : D < (1 + w - lam) ^ 2 := by dsimp only [D]; linarith
      calc Real.sqrt D < Real.sqrt ((1 + w - lam) ^ 2) := Real.sqrt_lt_sqrt hD_nn hD_lt
        _ = 1 + w - lam := Real.sqrt_sq hB_pos.le
    have hquad_iff : ∀ ζ ∈ Set.Ioo (0 : ℝ) 1,
        v lam ζ = w ↔ (2 * w * ζ - (1 + w - lam)) ^ 2 = D := by
      intro ζ hζ
      rw [hv_form ζ hζ]
      have hζ0 : ζ ≠ 0 := hζ.1.ne'
      have h1ζ : 1 - ζ ≠ 0 := by linarith [hζ.2]
      constructor
      · intro h
        have hclr : lam * ζ + (1 - ζ) = w * (ζ * (1 - ζ)) := by
          field_simp [hζ0, h1ζ] at h
          linarith
        dsimp only [D]
        linear_combination 4 * w * hclr
      · intro h
        have hclr : w * ζ ^ 2 - (1 + w - lam) * ζ + 1 = 0 := by
          dsimp only [D] at h
          have : 4 * w * (w * ζ ^ 2 - (1 + w - lam) * ζ + 1) = 0 := by linear_combination h
          exact (mul_eq_zero.mp this).resolve_left (by linarith)
        field_simp [hζ0, h1ζ]
        linear_combination hclr
    have hinv_pos : 0 < zetaInv lam w := by
      unfold zetaInv
      exact div_pos (by linarith) (by linarith)
    have hinv_le : zetaInv lam w ≤ ζstar := by
      unfold zetaInv
      dsimp only [ζstar]
      rw [div_le_div_iff₀ (by linarith) h1s_pos]
      have hgap : (1 + w - lam) * (1 + Real.sqrt lam) - 2 * w ≤ (1 + Real.sqrt lam) * Real.sqrt D := by
        by_cases hsign : (1 + w - lam) * (1 + Real.sqrt lam) - 2 * w ≤ 0
        · exact hsign.trans (mul_nonneg h1s_pos.le (Real.sqrt_nonneg D))
        · push Not at hsign
          have hsq_diff : ((1 + Real.sqrt lam) * Real.sqrt D) ^ 2 -
              ((1 + w - lam) * (1 + Real.sqrt lam) - 2 * w) ^ 2 =
              4 * w * Real.sqrt lam * (w - (1 + Real.sqrt lam) ^ 2) := by
            rw [mul_pow, Real.sq_sqrt hD_nn]
            dsimp only [D]
            rw [← hsq]
            ring
          have hsq_le : ((1 + w - lam) * (1 + Real.sqrt lam) - 2 * w) ^ 2 ≤
              ((1 + Real.sqrt lam) * Real.sqrt D) ^ 2 := by
            have : 0 ≤ 4 * w * Real.sqrt lam * (w - (1 + Real.sqrt lam) ^ 2) := by
              exact mul_nonneg (by positivity) (by linarith)
            linarith
          nlinarith [mul_nonneg h1s_pos.le (Real.sqrt_nonneg D)]
      linarith
    refine ⟨⟨hinv_pos, hinv_le⟩, ?_⟩
    intro ζ hζ
    have hζ_ioo : ζ ∈ Set.Ioo (0 : ℝ) 1 := ⟨hζ.1, lt_of_le_of_lt hζ.2 hζstar_lt1⟩
    rw [hquad_iff ζ hζ_ioo]
    have hD_sq : D = Real.sqrt D ^ 2 := (Real.sq_sqrt hD_nn).symm
    rw [hD_sq, sq_eq_sq_iff_eq_or_eq_neg]
    constructor
    · rintro (hpos | hneg)
      · have hplus_ge : ζstar ≤ ((1 + w - lam) + Real.sqrt D) / (2 * w) := by
          dsimp only [ζstar]
          rw [div_le_div_iff₀ h1s_pos (by linarith)]
          by_cases hsign : 2 * w - (1 + w - lam) * (1 + Real.sqrt lam) ≤ 0
          · linarith [mul_nonneg h1s_pos.le (Real.sqrt_nonneg D)]
          · push Not at hsign
            have hsq_diff : ((1 + Real.sqrt lam) * Real.sqrt D) ^ 2 -
                (2 * w - (1 + w - lam) * (1 + Real.sqrt lam)) ^ 2 =
                4 * w * Real.sqrt lam * (w - (1 + Real.sqrt lam) ^ 2) := by
              rw [mul_pow, Real.sq_sqrt hD_nn]
              dsimp only [D]
              rw [← hsq]
              ring
            have hsq_le : (2 * w - (1 + w - lam) * (1 + Real.sqrt lam)) ^ 2 ≤
                ((1 + Real.sqrt lam) * Real.sqrt D) ^ 2 := by
              have : 0 ≤ 4 * w * Real.sqrt lam * (w - (1 + Real.sqrt lam) ^ 2) :=
                mul_nonneg (by positivity) (by linarith)
              linarith
            nlinarith [mul_nonneg h1s_pos.le (Real.sqrt_nonneg D)]
        have hζ_eq_plus : ζ = ((1 + w - lam) + Real.sqrt D) / (2 * w) := by
          field_simp [hw_pos.ne']
          linarith
        have hζ_eq_star : ζ = ζstar := le_antisymm hζ.2 (hζ_eq_plus ▸ hplus_ge)
        have hw_eq : w = (1 + Real.sqrt lam) ^ 2 := by
          have hv1 : v lam ζ = w := (hquad_iff ζ hζ_ioo).mpr (by rw [hpos, ← hD_sq])
          rw [hζ_eq_star, hv_at_star] at hv1
          exact hv1.symm
        have hD0 : D = 0 := by rw [hD_fac, hw_eq, sub_self, zero_mul]
        unfold zetaInv
        rw [hζ_eq_plus]
        change ((1 + w - lam) + Real.sqrt D) / (2 * w) = ((1 + w - lam) - Real.sqrt D) / (2 * w)
        rw [hD0, Real.sqrt_zero, add_zero, sub_zero]
      · unfold zetaInv
        field_simp [hw_pos.ne']
        linarith
    · intro hζ_eq
      right
      rw [hζ_eq]
      unfold zetaInv
      change 2 * w * (((1 + w - lam) - Real.sqrt D) / (2 * w)) - (1 + w - lam) = -Real.sqrt D
      field_simp [hw_pos.ne']
      ring
