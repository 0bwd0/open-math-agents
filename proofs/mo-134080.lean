import OMAStatements.S_mo_134080
import Mathlib

open OMA.S_mo_134080

private lemma tanh_eq_sinh_div_cosh (x : ℝ) : Real.tanh x = Real.sinh x / Real.cosh x := by
  rw [Real.tanh_eq, Real.sinh_eq, Real.cosh_eq, div_div_div_cancel_right₀ (by norm_num)]

private lemma hasDerivAt_tanh (x : ℝ) : HasDerivAt Real.tanh ((Real.cosh x) ^ 2)⁻¹ x := by
  have hfn : Real.tanh = fun y => Real.sinh y / Real.cosh y := funext tanh_eq_sinh_div_cosh
  rw [hfn]
  have h := (Real.hasDerivAt_sinh x).div (Real.hasDerivAt_cosh x) (ne_of_gt (Real.cosh_pos x))
  have hsq := Real.cosh_sq_sub_sinh_sq x
  have hderiv_eq : (Real.cosh x * Real.cosh x - Real.sinh x * Real.sinh x) / Real.cosh x ^ 2 =
      ((Real.cosh x) ^ 2)⁻¹ := by
    rw [inv_eq_one_div]
    congr 1
    nlinarith
  exact hderiv_eq ▸ h

private lemma one_lt_cosh {u : ℝ} (hu : u ≠ 0) : 1 < Real.cosh u := by
  rw [Real.cosh_eq]
  have h1 : u + 1 < Real.exp u := Real.add_one_lt_exp hu
  have h2 : -u + 1 < Real.exp (-u) := Real.add_one_lt_exp (neg_ne_zero.mpr hu)
  linarith

private lemma sinh_gt_self {u : ℝ} (hu : 0 < u) : u < Real.sinh u := by
  have hmono : StrictMonoOn (fun t => Real.sinh t - t) (Set.Ici 0) := by
    apply strictMonoOn_of_hasDerivWithinAt_pos (convex_Ici 0)
    · fun_prop
    · intro x _
      exact ((Real.hasDerivAt_sinh x).sub (hasDerivAt_id x)).hasDerivWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      have h1 : 1 < Real.cosh x := one_lt_cosh (ne_of_gt hx)
      linarith
  have h0 : (0 : ℝ) ∈ Set.Ici 0 := Set.mem_Ici.mpr le_rfl
  have hu' : u ∈ Set.Ici 0 := le_of_lt hu
  have hlt := hmono h0 hu' hu
  simp only [Real.sinh_zero, sub_self] at hlt
  linarith

private lemma two_mul_sinh_mul_cosh (u : ℝ) : 2 * Real.sinh u * Real.cosh u = Real.sinh (2 * u) := by
  rw [Real.sinh_eq, Real.cosh_eq, Real.sinh_eq]
  have h1 : Real.exp (2 * u) = Real.exp u * Real.exp u := by
    rw [two_mul, Real.exp_add]
  have h2 : Real.exp (-(2 * u)) = Real.exp (-u) * Real.exp (-u) := by
    rw [show -(2 * u) = -u + -u by ring, Real.exp_add]
  rw [h1, h2]
  ring

private lemma strictAntiOn_tanh_div : StrictAntiOn (fun u => Real.tanh u / u) (Set.Ioi 0) := by
  apply strictAntiOn_of_hasDerivWithinAt_neg (convex_Ioi 0)
  · intro x hx
    exact ((hasDerivAt_tanh x).div (hasDerivAt_id x) (ne_of_gt hx)).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ioi] at hx
    exact ((hasDerivAt_tanh x).div (hasDerivAt_id x) (ne_of_gt hx)).hasDerivWithinAt
  · intro x hx
    rw [interior_Ioi, Set.mem_Ioi] at hx
    have hcosh : 0 < Real.cosh x := Real.cosh_pos x
    have hsinh : 2 * x < Real.sinh (2 * x) := sinh_gt_self (by linarith)
    have h2 : 2 * Real.sinh x * Real.cosh x = Real.sinh (2 * x) := two_mul_sinh_mul_cosh x
    have hnum : x - Real.sinh x * Real.cosh x < 0 := by linarith
    simp only [id_eq]
    rw [tanh_eq_sinh_div_cosh]
    have hne_c : Real.cosh x ≠ 0 := ne_of_gt hcosh
    have hne_x : x ≠ 0 := ne_of_gt hx
    have heq : (((Real.cosh x) ^ 2)⁻¹ * x - Real.sinh x / Real.cosh x * 1) / x ^ 2 =
        (x - Real.sinh x * Real.cosh x) / (x ^ 2 * Real.cosh x ^ 2) := by
      field_simp [hne_c, hne_x]
    rw [heq]
    exact div_neg_of_neg_of_pos hnum (by positivity)

private lemma tanh_pos_of_pos {u : ℝ} (hu : 0 < u) : 0 < Real.tanh u := by
  rw [tanh_eq_sinh_div_cosh]
  exact div_pos (lt_trans hu (sinh_gt_self hu)) (Real.cosh_pos u)

private lemma symmMix_shift (μ₁ μ₂ σ y : ℝ) (hσ : 0 < σ) :
    let b₀ := (μ₁ + μ₂) / 2
    let d := |μ₁ - μ₂| / 2
    symmMix μ₁ μ₂ σ (b₀ + y) =
      (Real.sqrt (2 * Real.pi) * σ)⁻¹ *
        Real.exp (-y ^ 2 / (2 * σ ^ 2) - d ^ 2 / (2 * σ ^ 2)) *
        Real.cosh (d * y / σ ^ 2) := by
  intro b₀ d
  unfold symmMix gaussPDF
  have hσ2 : σ ^ 2 ≠ 0 := ne_of_gt (sq_pos_of_pos hσ)
  have hpair :
      (b₀ + y - μ₁ = y + d ∧ b₀ + y - μ₂ = y - d) ∨
      (b₀ + y - μ₁ = y - d ∧ b₀ + y - μ₂ = y + d) := by
    dsimp only [b₀, d]
    rcases le_or_gt μ₁ μ₂ with h | h
    · left
      rw [abs_of_nonpos (sub_nonpos.mpr h)]
      constructor <;> ring
    · right
      rw [abs_of_pos (sub_pos.mpr h)]
      constructor <;> ring
  have hcomb :
      (1 / 2 : ℝ) * Real.exp (-(y + d) ^ 2 / (2 * σ ^ 2)) +
      (1 / 2 : ℝ) * Real.exp (-(y - d) ^ 2 / (2 * σ ^ 2)) =
      Real.exp (-y ^ 2 / (2 * σ ^ 2) - d ^ 2 / (2 * σ ^ 2)) * Real.cosh (d * y / σ ^ 2) := by
    rw [Real.cosh_eq]
    have e1 : -(y + d) ^ 2 / (2 * σ ^ 2) =
        (-y ^ 2 / (2 * σ ^ 2) - d ^ 2 / (2 * σ ^ 2)) + -(d * y / σ ^ 2) := by
      field_simp [hσ2]; ring
    have e2 : -(y - d) ^ 2 / (2 * σ ^ 2) =
        (-y ^ 2 / (2 * σ ^ 2) - d ^ 2 / (2 * σ ^ 2)) + (d * y / σ ^ 2) := by
      field_simp [hσ2]; ring
    rw [e1, e2, Real.exp_add, Real.exp_add]
    ring
  rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2]
    calc (1 / 2 : ℝ) * ((Real.sqrt (2 * Real.pi) * σ)⁻¹ * Real.exp (-(y + d) ^ 2 / (2 * σ ^ 2))) +
          (1 / 2 : ℝ) * ((Real.sqrt (2 * Real.pi) * σ)⁻¹ * Real.exp (-(y - d) ^ 2 / (2 * σ ^ 2)))
        = (Real.sqrt (2 * Real.pi) * σ)⁻¹ *
            ((1 / 2 : ℝ) * Real.exp (-(y + d) ^ 2 / (2 * σ ^ 2)) +
             (1 / 2 : ℝ) * Real.exp (-(y - d) ^ 2 / (2 * σ ^ 2))) := by ring
      _ = _ := by rw [hcomb]; ring
  · rw [h1, h2]
    calc (1 / 2 : ℝ) * ((Real.sqrt (2 * Real.pi) * σ)⁻¹ * Real.exp (-(y - d) ^ 2 / (2 * σ ^ 2))) +
          (1 / 2 : ℝ) * ((Real.sqrt (2 * Real.pi) * σ)⁻¹ * Real.exp (-(y + d) ^ 2 / (2 * σ ^ 2)))
        = (Real.sqrt (2 * Real.pi) * σ)⁻¹ *
            ((1 / 2 : ℝ) * Real.exp (-(y + d) ^ 2 / (2 * σ ^ 2)) +
             (1 / 2 : ℝ) * Real.exp (-(y - d) ^ 2 / (2 * σ ^ 2))) := by ring
      _ = _ := by rw [hcomb]; ring

private lemma exists_unique_root {d σ : ℝ} (hd : 0 ≤ d) (hσ : 0 < σ) :
    ∃! c₀ : ℝ, 0 < c₀ ∧ c₀ / σ - σ / c₀ = (d / σ) * Real.tanh (d * c₀ / σ ^ 2) := by
  have huniq : ∀ c₁ c₂ : ℝ, 0 < c₁ → 0 < c₂ →
      c₁ / σ - σ / c₁ = (d / σ) * Real.tanh (d * c₁ / σ ^ 2) →
      c₂ / σ - σ / c₂ = (d / σ) * Real.tanh (d * c₂ / σ ^ 2) → c₁ = c₂ := by
    intro c₁ c₂ hc₁ hc₂ heq₁ heq₂
    rcases eq_or_lt_of_le hd with rfl | hd_pos
    · simp only [zero_div, zero_mul, Real.tanh_zero, mul_zero] at heq₁ heq₂
      have h1 : c₁ ^ 2 = σ ^ 2 := by
        have : c₁ / σ = σ / c₁ := sub_eq_zero.mp heq₁
        have hne1 : σ ≠ 0 := ne_of_gt hσ
        have hne2 : c₁ ≠ 0 := ne_of_gt hc₁
        field_simp [hne1, hne2] at this
        linarith
      have h2 : c₂ ^ 2 = σ ^ 2 := by
        have : c₂ / σ = σ / c₂ := sub_eq_zero.mp heq₂
        have hne1 : σ ≠ 0 := ne_of_gt hσ
        have hne2 : c₂ ≠ 0 := ne_of_gt hc₂
        field_simp [hne1, hne2] at this
        linarith
      nlinarith
    · have hdiv : ∀ c : ℝ, 0 < c →
          c / σ - σ / c = (d / σ) * Real.tanh (d * c / σ ^ 2) →
          1 / σ - σ / c ^ 2 = (d ^ 2 / σ ^ 3) * (Real.tanh (d * c / σ ^ 2) / (d * c / σ ^ 2)) := by
        intro c hc heq
        have h1 : (c / σ - σ / c) / c = ((d / σ) * Real.tanh (d * c / σ ^ 2)) / c :=
          congrArg (· / c) heq
        have hne_c : c ≠ 0 := ne_of_gt hc
        have hne_s : σ ≠ 0 := ne_of_gt hσ
        have hne_d : d ≠ 0 := ne_of_gt hd_pos
        calc 1 / σ - σ / c ^ 2 = (c / σ - σ / c) / c := by field_simp [hne_c, hne_s]
          _ = ((d / σ) * Real.tanh (d * c / σ ^ 2)) / c := h1
          _ = (d ^ 2 / σ ^ 3) * (Real.tanh (d * c / σ ^ 2) / (d * c / σ ^ 2)) := by
            field_simp [hne_c, hne_s, hne_d]
      have hA := hdiv c₁ hc₁ heq₁
      have hB := hdiv c₂ hc₂ heq₂
      rcases lt_trichotomy c₁ c₂ with hlt | rfl | hgt
      · exfalso
        have hlhs : 1 / σ - σ / c₁ ^ 2 < 1 / σ - σ / c₂ ^ 2 := by
          have : σ / c₂ ^ 2 < σ / c₁ ^ 2 :=
            div_lt_div_of_pos_left hσ (sq_pos_of_pos hc₁) (sq_lt_sq' (by linarith) hlt)
          linarith
        have hrhs : (d ^ 2 / σ ^ 3) * (Real.tanh (d * c₂ / σ ^ 2) / (d * c₂ / σ ^ 2)) <
            (d ^ 2 / σ ^ 3) * (Real.tanh (d * c₁ / σ ^ 2) / (d * c₁ / σ ^ 2)) := by
          apply mul_lt_mul_of_pos_left _ (by positivity)
          apply strictAntiOn_tanh_div
          · exact Set.mem_Ioi.mpr (by positivity)
          · exact Set.mem_Ioi.mpr (by positivity)
          · exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hlt hd_pos) (sq_pos_of_pos hσ)
        linarith
      · rfl
      · exfalso
        have hlhs : 1 / σ - σ / c₂ ^ 2 < 1 / σ - σ / c₁ ^ 2 := by
          have : σ / c₁ ^ 2 < σ / c₂ ^ 2 :=
            div_lt_div_of_pos_left hσ (sq_pos_of_pos hc₂) (sq_lt_sq' (by linarith) hgt)
          linarith
        have hrhs : (d ^ 2 / σ ^ 3) * (Real.tanh (d * c₁ / σ ^ 2) / (d * c₁ / σ ^ 2)) <
            (d ^ 2 / σ ^ 3) * (Real.tanh (d * c₂ / σ ^ 2) / (d * c₂ / σ ^ 2)) := by
          apply mul_lt_mul_of_pos_left _ (by positivity)
          apply strictAntiOn_tanh_div
          · exact Set.mem_Ioi.mpr (by positivity)
          · exact Set.mem_Ioi.mpr (by positivity)
          · exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hgt hd_pos) (sq_pos_of_pos hσ)
        linarith
  rcases eq_or_lt_of_le hd with rfl | hd_pos
  · refine ⟨σ, ⟨hσ, ?_⟩, fun c ⟨hc, heq⟩ => huniq c σ hc hσ heq ?_⟩
    · simp [ne_of_gt hσ]
    · simp [ne_of_gt hσ]
  · let f : ℝ → ℝ := fun c => c / σ - σ / c - (d / σ) * Real.tanh (d * c / σ ^ 2)
    have hle : σ ≤ 2 * σ + d := by linarith
    have hcont : ContinuousOn f (Set.Icc σ (2 * σ + d)) := by
      have h1 : ContinuousOn (fun c => c / σ - σ / c) (Set.Icc σ (2 * σ + d)) := by
        apply ContinuousOn.sub
        · exact continuousOn_id.div_const σ
        · exact continuousOn_const.div continuousOn_id (fun x hx => ne_of_gt (lt_of_lt_of_le hσ hx.1))
      have h2 : ContinuousOn (fun c => (d / σ) * Real.tanh (d * c / σ ^ 2))
          (Set.Icc σ (2 * σ + d)) := by
        have htanh : Continuous Real.tanh := by
          have hfn : Real.tanh = fun y => Real.sinh y / Real.cosh y := funext tanh_eq_sinh_div_cosh
          rw [hfn]
          exact Real.continuous_sinh.div Real.continuous_cosh (fun y => ne_of_gt (Real.cosh_pos y))
        exact (continuous_const.mul (htanh.comp ((continuous_const.mul continuous_id).div_const _))).continuousOn
      exact h1.sub h2
    have hf_lo : f σ ≤ 0 := by
      dsimp only [f]
      rw [div_self (ne_of_gt hσ), sub_self, zero_sub]
      have hpos : 0 < (d / σ) * Real.tanh (d * σ / σ ^ 2) :=
        mul_pos (div_pos hd_pos hσ) (tanh_pos_of_pos (by positivity))
      linarith
    have hf_hi : 0 ≤ f (2 * σ + d) := by
      dsimp only [f]
      have hlt1 : Real.tanh (d * (2 * σ + d) / σ ^ 2) < 1 := Real.tanh_lt_one _
      have hdiv1 : σ / (2 * σ + d) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
      have hdiv2 : (2 * σ + d) / σ = 2 + d / σ := by
        field_simp [ne_of_gt hσ]
      have hmul : (d / σ) * Real.tanh (d * (2 * σ + d) / σ ^ 2) < d / σ := by
        nlinarith [div_pos hd_pos hσ]
      linarith
    obtain ⟨c₀, hc₀_mem, hc₀_zero⟩ := intermediate_value_Icc hle hcont ⟨hf_lo, hf_hi⟩
    have hc₀_pos : 0 < c₀ := lt_of_lt_of_le hσ hc₀_mem.1
    have hc₀_eq : c₀ / σ - σ / c₀ = (d / σ) * Real.tanh (d * c₀ / σ ^ 2) := sub_eq_zero.mp hc₀_zero
    exact ⟨c₀, ⟨hc₀_pos, hc₀_eq⟩, fun c ⟨hc, heq⟩ => huniq c c₀ hc hc₀_pos heq hc₀_eq⟩

private lemma feasibility {μ₁ μ₂ σ c₀ : ℝ} (hσ : 0 < σ) (hc₀ : 0 < c₀)
    (heq : c₀ / σ - σ / c₀ = ((|μ₁ - μ₂| / 2) / σ) * Real.tanh ((|μ₁ - μ₂| / 2) * c₀ / σ ^ 2)) :
    let b₀ := (μ₁ + μ₂) / 2
    let d := |μ₁ - μ₂| / 2
    ∀ x : ℝ, symmMix μ₁ μ₂ σ x ≤ optScale d σ c₀ * gaussPDF b₀ c₀ x := by
  intro b₀ d x
  have hd : 0 ≤ d := div_nonneg (abs_nonneg _) (by norm_num)
  have hσ2 : σ ^ 2 ≠ 0 := ne_of_gt (sq_pos_of_pos hσ)
  have hc₀2 : c₀ ^ 2 ≠ 0 := ne_of_gt (sq_pos_of_pos hc₀)
  -- Express x = b₀ + y
  set y := x - b₀ with hy_def
  have hx : x = b₀ + y := by ring
  rw [hx, symmMix_shift μ₁ μ₂ σ y hσ]
  unfold optScale gaussPDF
  have hpi : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  have hrhs_simp :
      (c₀ / σ) * Real.exp (-d ^ 2 / (2 * σ ^ 2) - (c₀ ^ 2 - σ ^ 2) / (2 * σ ^ 2)) *
        Real.cosh (d * c₀ / σ ^ 2) *
        ((Real.sqrt (2 * Real.pi) * c₀)⁻¹ * Real.exp (-(b₀ + y - b₀) ^ 2 / (2 * c₀ ^ 2))) =
      (Real.sqrt (2 * Real.pi) * σ)⁻¹ * Real.exp (-d ^ 2 / (2 * σ ^ 2)) *
        (Real.exp (-(c₀ ^ 2 - σ ^ 2) / (2 * σ ^ 2) - y ^ 2 / (2 * c₀ ^ 2)) *
          Real.cosh (d * c₀ / σ ^ 2)) := by
    have hne_c : c₀ ≠ 0 := ne_of_gt hc₀
    have hne_s : σ ≠ 0 := ne_of_gt hσ
    have hne_p : Real.sqrt (2 * Real.pi) ≠ 0 := ne_of_gt hpi
    have hexp1 : Real.exp (-d ^ 2 / (2 * σ ^ 2) - (c₀ ^ 2 - σ ^ 2) / (2 * σ ^ 2)) *
        Real.exp (-(b₀ + y - b₀) ^ 2 / (2 * c₀ ^ 2)) =
        Real.exp (-d ^ 2 / (2 * σ ^ 2)) *
        Real.exp (-(c₀ ^ 2 - σ ^ 2) / (2 * σ ^ 2) - y ^ 2 / (2 * c₀ ^ 2)) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1; ring
    calc (c₀ / σ) * Real.exp (-d ^ 2 / (2 * σ ^ 2) - (c₀ ^ 2 - σ ^ 2) / (2 * σ ^ 2)) *
            Real.cosh (d * c₀ / σ ^ 2) *
            ((Real.sqrt (2 * Real.pi) * c₀)⁻¹ * Real.exp (-(b₀ + y - b₀) ^ 2 / (2 * c₀ ^ 2)))
        = (c₀ / σ) * (Real.sqrt (2 * Real.pi) * c₀)⁻¹ *
            (Real.exp (-d ^ 2 / (2 * σ ^ 2) - (c₀ ^ 2 - σ ^ 2) / (2 * σ ^ 2)) *
             Real.exp (-(b₀ + y - b₀) ^ 2 / (2 * c₀ ^ 2))) *
            Real.cosh (d * c₀ / σ ^ 2) := by ring
      _ = (Real.sqrt (2 * Real.pi) * σ)⁻¹ *
            (Real.exp (-d ^ 2 / (2 * σ ^ 2)) *
             Real.exp (-(c₀ ^ 2 - σ ^ 2) / (2 * σ ^ 2) - y ^ 2 / (2 * c₀ ^ 2))) *
            Real.cosh (d * c₀ / σ ^ 2) := by
          rw [hexp1]
          congr 2
          field_simp [hne_c, hne_s, hne_p]
      _ = _ := by ring
  rw [hrhs_simp]
  have hlhs_simp :
      (Real.sqrt (2 * Real.pi) * σ)⁻¹ *
        Real.exp (-y ^ 2 / (2 * σ ^ 2) - d ^ 2 / (2 * σ ^ 2)) *
        Real.cosh (d * y / σ ^ 2) =
      (Real.sqrt (2 * Real.pi) * σ)⁻¹ * Real.exp (-d ^ 2 / (2 * σ ^ 2)) *
        (Real.exp (-y ^ 2 / (2 * σ ^ 2)) * Real.cosh (d * y / σ ^ 2)) := by
    rw [sub_eq_add_neg, Real.exp_add]
    ring
  rw [hlhs_simp]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  -- Now prove exp (-y^2 / (2*σ^2)) * cosh (d*y/σ^2) ≤ exp (-(c₀^2 - σ^2)/(2*σ^2) - y^2/(2*c₀^2)) * cosh (d*c₀/σ^2)
  let h : ℝ → ℝ := fun t => -(1 / σ ^ 2 - 1 / c₀ ^ 2) * t ^ 2 / 2 + Real.log (Real.cosh (d * t / σ ^ 2))
  have hh_le : h y ≤ h c₀ := by
    have heven : h (-y) = h y := by
      dsimp only [h]
      rw [neg_sq, mul_neg, neg_div, Real.cosh_neg]
    suffices hnonneg : ∀ t : ℝ, 0 ≤ t → h t ≤ h c₀ by
      rcases le_or_gt 0 y with hy | hy
      · exact hnonneg y hy
      · rw [← heven]
        exact hnonneg (-y) (by linarith)
    intro t ht
    rcases eq_or_lt_of_le hd with hd0 | hd_pos
    · have hc_eq : c₀ = σ := by
        change c₀ / σ - σ / c₀ = (d / σ) * Real.tanh (d * c₀ / σ ^ 2) at heq
        rw [← hd0] at heq
        simp only [zero_div, zero_mul, Real.tanh_zero, mul_zero] at heq
        have h1 : c₀ / σ = σ / c₀ := sub_eq_zero.mp heq
        field_simp [ne_of_gt hσ, ne_of_gt hc₀] at h1
        nlinarith
      dsimp only [h]
      rw [hc_eq, ← hd0]
      simp
    · have hderiv : ∀ u : ℝ, HasDerivAt h
          (-(1 / σ ^ 2 - 1 / c₀ ^ 2) * u + (d / σ ^ 2) * Real.tanh (d * u / σ ^ 2)) u := by
        intro u
        have h1 : HasDerivAt (fun s => -(1 / σ ^ 2 - 1 / c₀ ^ 2) * s ^ 2 / 2)
            (-(1 / σ ^ 2 - 1 / c₀ ^ 2) * u) u := by
          have hraw := ((hasDerivAt_pow 2 u).const_mul (-(1 / σ ^ 2 - 1 / c₀ ^ 2))).div_const 2
          have hdeq : -(1 / σ ^ 2 - 1 / c₀ ^ 2) * ((2 : ℕ) * u ^ (2 - 1)) / 2 =
              -(1 / σ ^ 2 - 1 / c₀ ^ 2) * u := by
            norm_num; ring
          exact hdeq ▸ hraw
        have h2 : HasDerivAt (fun s => Real.log (Real.cosh (d * s / σ ^ 2)))
            ((d / σ ^ 2) * Real.tanh (d * u / σ ^ 2)) u := by
          have ha : HasDerivAt (fun s => d * s / σ ^ 2) (d / σ ^ 2) u := by
            have hraw := ((hasDerivAt_id u).const_mul d).div_const (σ ^ 2)
            simpa only [id_eq, mul_one] using hraw
          have hb : HasDerivAt (fun s => Real.cosh (d * s / σ ^ 2))
              (Real.sinh (d * u / σ ^ 2) * (d / σ ^ 2)) u := ha.cosh
          have hc : HasDerivAt (fun s => Real.log (Real.cosh (d * s / σ ^ 2)))
              (Real.sinh (d * u / σ ^ 2) * (d / σ ^ 2) / Real.cosh (d * u / σ ^ 2)) u :=
            hb.log (ne_of_gt (Real.cosh_pos _))
          convert hc using 1
          rw [tanh_eq_sinh_div_cosh]
          ring
        exact h1.add h2
      have hcrit : 1 / σ ^ 2 - 1 / c₀ ^ 2 =
          (d ^ 2 / σ ^ 4) * (Real.tanh (d * c₀ / σ ^ 2) / (d * c₀ / σ ^ 2)) := by
        have h1 : (c₀ / σ - σ / c₀) / (σ * c₀) =
            ((d / σ) * Real.tanh (d * c₀ / σ ^ 2)) / (σ * c₀) :=
          congrArg (· / (σ * c₀)) heq
        have hne_c : c₀ ≠ 0 := ne_of_gt hc₀
        have hne_s : σ ≠ 0 := ne_of_gt hσ
        have hne_d : d ≠ 0 := ne_of_gt hd_pos
        calc 1 / σ ^ 2 - 1 / c₀ ^ 2 = (c₀ / σ - σ / c₀) / (σ * c₀) := by field_simp [hne_c, hne_s]
          _ = ((d / σ) * Real.tanh (d * c₀ / σ ^ 2)) / (σ * c₀) := h1
          _ = (d ^ 2 / σ ^ 4) * (Real.tanh (d * c₀ / σ ^ 2) / (d * c₀ / σ ^ 2)) := by
            field_simp [hne_c, hne_s, hne_d]
      have hderiv_factor : ∀ u : ℝ, 0 < u →
          -(1 / σ ^ 2 - 1 / c₀ ^ 2) * u + (d / σ ^ 2) * Real.tanh (d * u / σ ^ 2) =
          u * (d ^ 2 / σ ^ 4) *
            (Real.tanh (d * u / σ ^ 2) / (d * u / σ ^ 2) -
             Real.tanh (d * c₀ / σ ^ 2) / (d * c₀ / σ ^ 2)) := by
        intro u hu
        rw [hcrit]
        have hne_u : u ≠ 0 := ne_of_gt hu
        have hne_s : σ ≠ 0 := ne_of_gt hσ
        have hne_d : d ≠ 0 := ne_of_gt hd_pos
        field_simp [hne_u, hne_s, hne_d]
        ring
      have hcont_h : Continuous h :=
        continuous_iff_continuousAt.mpr (fun u => (hderiv u).continuousAt)
      rcases le_or_gt t c₀ with hle | hgt
      · have hmono : MonotoneOn h (Set.Icc 0 c₀) := by
          apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 c₀) hcont_h.continuousOn
          · intro u _
            exact (hderiv u).hasDerivWithinAt
          · intro u hu
            rw [interior_Icc, Set.mem_Ioo] at hu
            have hu1 : 0 < u := hu.1
            have hu2 : u < c₀ := hu.2
            rw [hderiv_factor u hu1]
            have hanti : Real.tanh (d * c₀ / σ ^ 2) / (d * c₀ / σ ^ 2) <
                Real.tanh (d * u / σ ^ 2) / (d * u / σ ^ 2) := by
              apply strictAntiOn_tanh_div
              · exact Set.mem_Ioi.mpr (by positivity)
              · exact Set.mem_Ioi.mpr (by positivity)
              · exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hu2 hd_pos) (sq_pos_of_pos hσ)
            have hfac : 0 < u * (d ^ 2 / σ ^ 4) := by positivity
            nlinarith
        exact hmono ⟨ht, hle⟩ ⟨le_of_lt hc₀, le_refl c₀⟩ hle
      · have hanti : AntitoneOn h (Set.Ici c₀) := by
          apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici c₀) hcont_h.continuousOn
          · intro u _
            exact (hderiv u).hasDerivWithinAt
          · intro u hu
            rw [interior_Ici, Set.mem_Ioi] at hu
            have hu_pos : 0 < u := lt_trans hc₀ hu
            rw [hderiv_factor u hu_pos]
            have hdec : Real.tanh (d * u / σ ^ 2) / (d * u / σ ^ 2) <
                Real.tanh (d * c₀ / σ ^ 2) / (d * c₀ / σ ^ 2) := by
              apply strictAntiOn_tanh_div
              · exact Set.mem_Ioi.mpr (by positivity)
              · exact Set.mem_Ioi.mpr (by positivity)
              · exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hu hd_pos) (sq_pos_of_pos hσ)
            have hfac : 0 < u * (d ^ 2 / σ ^ 4) := by positivity
            nlinarith
        exact hanti (Set.mem_Ici.mpr le_rfl) (le_of_lt hgt) (le_of_lt hgt)
  -- Exponentiate h y ≤ h c₀
  have hexp_le : Real.exp (h y) ≤ Real.exp (h c₀) := Real.exp_le_exp.mpr hh_le
  dsimp only [h] at hexp_le
  rw [Real.exp_add, Real.exp_add,
      Real.exp_log (Real.cosh_pos _), Real.exp_log (Real.cosh_pos _)] at hexp_le
  have hl : Real.exp (-y ^ 2 / (2 * σ ^ 2)) * Real.cosh (d * y / σ ^ 2) =
      Real.exp (-y ^ 2 / (2 * c₀ ^ 2)) *
        (Real.exp (-(1 / σ ^ 2 - 1 / c₀ ^ 2) * y ^ 2 / 2) * Real.cosh (d * y / σ ^ 2)) := by
    rw [← mul_assoc, ← Real.exp_add]
    congr 2
    field_simp [hσ2, hc₀2]
    ring
  have hr : Real.exp (-(c₀ ^ 2 - σ ^ 2) / (2 * σ ^ 2) - y ^ 2 / (2 * c₀ ^ 2)) *
        Real.cosh (d * c₀ / σ ^ 2) =
      Real.exp (-y ^ 2 / (2 * c₀ ^ 2)) *
        (Real.exp (-(1 / σ ^ 2 - 1 / c₀ ^ 2) * c₀ ^ 2 / 2) * Real.cosh (d * c₀ / σ ^ 2)) := by
    rw [← mul_assoc, ← Real.exp_add]
    congr 2
    field_simp [hσ2, hc₀2]
    ring
  rw [hl, hr]
  exact mul_le_mul_of_nonneg_left hexp_le (le_of_lt (Real.exp_pos _))

private lemma contact_eq (μ₁ μ₂ σ c₀ : ℝ) (hσ : 0 < σ) (hc₀ : 0 < c₀) :
    let b₀ := (μ₁ + μ₂) / 2
    let d := |μ₁ - μ₂| / 2
    symmMix μ₁ μ₂ σ (b₀ + c₀) = optScale d σ c₀ * gaussPDF b₀ c₀ (b₀ + c₀) ∧
    symmMix μ₁ μ₂ σ (b₀ - c₀) = optScale d σ c₀ * gaussPDF b₀ c₀ (b₀ - c₀) := by
  intro b₀ d
  have hpi : Real.sqrt (2 * Real.pi) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by positivity))
  have hne_s : σ ≠ 0 := ne_of_gt hσ
  have hne_c : c₀ ≠ 0 := ne_of_gt hc₀
  constructor
  · rw [symmMix_shift μ₁ μ₂ σ c₀ hσ]
    unfold optScale gaussPDF
    have hexp : -d ^ 2 / (2 * σ ^ 2) - (c₀ ^ 2 - σ ^ 2) / (2 * σ ^ 2) +
        (-(b₀ + c₀ - b₀) ^ 2 / (2 * c₀ ^ 2)) =
        -c₀ ^ 2 / (2 * σ ^ 2) - d ^ 2 / (2 * σ ^ 2) := by
      field_simp [hne_s, hne_c]; ring
    calc (Real.sqrt (2 * Real.pi) * σ)⁻¹ *
            Real.exp (-c₀ ^ 2 / (2 * σ ^ 2) - d ^ 2 / (2 * σ ^ 2)) * Real.cosh (d * c₀ / σ ^ 2)
        = (c₀ / σ) * (Real.sqrt (2 * Real.pi) * c₀)⁻¹ *
            (Real.exp (-d ^ 2 / (2 * σ ^ 2) - (c₀ ^ 2 - σ ^ 2) / (2 * σ ^ 2)) *
             Real.exp (-(b₀ + c₀ - b₀) ^ 2 / (2 * c₀ ^ 2))) * Real.cosh (d * c₀ / σ ^ 2) := by
          rw [← Real.exp_add, hexp]
          congr 2
          field_simp [hpi, hne_s, hne_c]
      _ = _ := by ring
  · have hsub : b₀ - c₀ = b₀ + (-c₀) := by ring
    rw [hsub, symmMix_shift μ₁ μ₂ σ (-c₀) hσ]
    unfold optScale gaussPDF
    have hcosh_neg : Real.cosh (d * -c₀ / σ ^ 2) = Real.cosh (d * c₀ / σ ^ 2) := by
      have : d * -c₀ / σ ^ 2 = -(d * c₀ / σ ^ 2) := by ring
      rw [this, Real.cosh_neg]
    rw [neg_sq]
    change (Real.sqrt (2 * Real.pi) * σ)⁻¹ *
        Real.exp (-c₀ ^ 2 / (2 * σ ^ 2) - d ^ 2 / (2 * σ ^ 2)) *
        Real.cosh (d * -c₀ / σ ^ 2) = _
    rw [hcosh_neg]
    have hexp : -d ^ 2 / (2 * σ ^ 2) - (c₀ ^ 2 - σ ^ 2) / (2 * σ ^ 2) +
        (-(b₀ + -c₀ - b₀) ^ 2 / (2 * c₀ ^ 2)) =
        -c₀ ^ 2 / (2 * σ ^ 2) - d ^ 2 / (2 * σ ^ 2) := by
      field_simp [hne_s, hne_c]; ring
    calc (Real.sqrt (2 * Real.pi) * σ)⁻¹ *
            Real.exp (-c₀ ^ 2 / (2 * σ ^ 2) - d ^ 2 / (2 * σ ^ 2)) * Real.cosh (d * c₀ / σ ^ 2)
        = (c₀ / σ) * (Real.sqrt (2 * Real.pi) * c₀)⁻¹ *
            (Real.exp (-d ^ 2 / (2 * σ ^ 2) - (c₀ ^ 2 - σ ^ 2) / (2 * σ ^ 2)) *
             Real.exp (-(b₀ + -c₀ - b₀) ^ 2 / (2 * c₀ ^ 2))) * Real.cosh (d * c₀ / σ ^ 2) := by
          rw [← Real.exp_add, hexp]
          congr 2
          field_simp [hpi, hne_s, hne_c]
      _ = _ := by ring

theorem OMA.solution : type_of% @OMA.S_mo_134080.main := by
  intro μ₁ μ₂ σ hσ
  dsimp only
  set b₀ : ℝ := (μ₁ + μ₂) / 2
  set d : ℝ := |μ₁ - μ₂| / 2
  have hd : 0 ≤ d := div_nonneg (abs_nonneg _) (by norm_num)
  refine ⟨exists_unique_root hd hσ, ?_⟩
  intro c₀ hc₀ heq
  set a₀ : ℝ := optScale d σ c₀
  have ha₀ : 0 < a₀ := by
    dsimp only [a₀, optScale]
    exact mul_pos (mul_pos (div_pos hc₀ hσ) (Real.exp_pos _)) (Real.cosh_pos _)
  refine ⟨ha₀, feasibility hσ hc₀ heq, ?_⟩
  intro a b c ha hc hcov
  obtain ⟨hcp, hcm⟩ := contact_eq μ₁ μ₂ σ c₀ hσ hc₀
  have h1 : a₀ * gaussPDF b₀ c₀ (b₀ + c₀) ≤ a * gaussPDF b c (b₀ + c₀) := by
    rw [← hcp]; exact hcov (b₀ + c₀)
  have h2 : a₀ * gaussPDF b₀ c₀ (b₀ - c₀) ≤ a * gaussPDF b c (b₀ - c₀) := by
    rw [← hcm]; exact hcov (b₀ - c₀)
  have hg_pos : ∀ μ s x : ℝ, 0 < s → 0 < gaussPDF μ s x := by
    intro μ s x hs
    unfold gaussPDF
    have hpi : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
    exact mul_pos (inv_pos.mpr (mul_pos hpi hs)) (Real.exp_pos _)
  have hprod :
      (a₀ * gaussPDF b₀ c₀ (b₀ + c₀)) * (a₀ * gaussPDF b₀ c₀ (b₀ - c₀)) ≤
      (a * gaussPDF b c (b₀ + c₀)) * (a * gaussPDF b c (b₀ - c₀)) :=
    mul_le_mul h1 h2 (le_of_lt (mul_pos ha₀ (hg_pos b₀ c₀ (b₀ - c₀) hc₀)))
      (le_of_lt (mul_pos ha (hg_pos b c (b₀ + c₀) hc)))
  unfold gaussPDF at hprod
  have hpi : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  have hne_p : Real.sqrt (2 * Real.pi) ≠ 0 := ne_of_gt hpi
  have hne_c₀ : c₀ ≠ 0 := ne_of_gt hc₀
  have hne_c : c ≠ 0 := ne_of_gt hc
  have hlhs_prod :
      (a₀ * ((Real.sqrt (2 * Real.pi) * c₀)⁻¹ * Real.exp (-(b₀ + c₀ - b₀) ^ 2 / (2 * c₀ ^ 2)))) *
      (a₀ * ((Real.sqrt (2 * Real.pi) * c₀)⁻¹ * Real.exp (-(b₀ - c₀ - b₀) ^ 2 / (2 * c₀ ^ 2)))) =
      (Real.sqrt (2 * Real.pi))⁻¹ ^ 2 * (a₀ ^ 2 / c₀ ^ 2 * Real.exp (-1)) := by
    have he : -(b₀ + c₀ - b₀) ^ 2 / (2 * c₀ ^ 2) + -(b₀ - c₀ - b₀) ^ 2 / (2 * c₀ ^ 2) = -1 := by
      field_simp [hne_c₀]; ring
    calc _ = (Real.sqrt (2 * Real.pi))⁻¹ ^ 2 * (a₀ ^ 2 / c₀ ^ 2) *
          (Real.exp (-(b₀ + c₀ - b₀) ^ 2 / (2 * c₀ ^ 2)) *
           Real.exp (-(b₀ - c₀ - b₀) ^ 2 / (2 * c₀ ^ 2))) := by
          field_simp [hne_p, hne_c₀]
      _ = _ := by rw [← Real.exp_add, he]; ring
  have hrhs_prod :
      (a * ((Real.sqrt (2 * Real.pi) * c)⁻¹ * Real.exp (-(b₀ + c₀ - b) ^ 2 / (2 * c ^ 2)))) *
      (a * ((Real.sqrt (2 * Real.pi) * c)⁻¹ * Real.exp (-(b₀ - c₀ - b) ^ 2 / (2 * c ^ 2)))) =
      (Real.sqrt (2 * Real.pi))⁻¹ ^ 2 *
        (a ^ 2 / c ^ 2 * Real.exp (-(c₀ ^ 2 / c ^ 2) - (b - b₀) ^ 2 / c ^ 2)) := by
    have he : -(b₀ + c₀ - b) ^ 2 / (2 * c ^ 2) + -(b₀ - c₀ - b) ^ 2 / (2 * c ^ 2) =
        -(c₀ ^ 2 / c ^ 2) - (b - b₀) ^ 2 / c ^ 2 := by
      field_simp [hne_c]; ring
    calc _ = (Real.sqrt (2 * Real.pi))⁻¹ ^ 2 * (a ^ 2 / c ^ 2) *
          (Real.exp (-(b₀ + c₀ - b) ^ 2 / (2 * c ^ 2)) *
           Real.exp (-(b₀ - c₀ - b) ^ 2 / (2 * c ^ 2))) := by
          field_simp [hne_p, hne_c]
      _ = _ := by rw [← Real.exp_add, he]; ring
  rw [hlhs_prod, hrhs_prod] at hprod
  have hbase : a₀ ^ 2 / c₀ ^ 2 * Real.exp (-1) ≤
      a ^ 2 / c ^ 2 * Real.exp (-(c₀ ^ 2 / c ^ 2) - (b - b₀) ^ 2 / c ^ 2) :=
    le_of_mul_le_mul_left hprod (by positivity)
  set t : ℝ := c₀ ^ 2 / c ^ 2
  have ht_pos : 0 < t := by positivity
  set F1 : ℝ := t⁻¹ * Real.exp (t - 1)
  set F2 : ℝ := Real.exp ((b - b₀) ^ 2 / c ^ 2)
  have hkey : a₀ ^ 2 * (F1 * F2) ≤ a ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_right hbase
      (le_of_lt (mul_pos (sq_pos_of_pos hc) (Real.exp_pos (t + (b - b₀) ^ 2 / c ^ 2))))
    have hL : a₀ ^ 2 / c₀ ^ 2 * Real.exp (-1) * (c ^ 2 * Real.exp (t + (b - b₀) ^ 2 / c ^ 2)) =
        a₀ ^ 2 * (F1 * F2) := by
      dsimp only [F1, F2, t]
      have hexp : Real.exp (-1) * Real.exp (c₀ ^ 2 / c ^ 2 + (b - b₀) ^ 2 / c ^ 2) =
          Real.exp (c₀ ^ 2 / c ^ 2 - 1) * Real.exp ((b - b₀) ^ 2 / c ^ 2) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      calc a₀ ^ 2 / c₀ ^ 2 * Real.exp (-1) * (c ^ 2 * Real.exp (c₀ ^ 2 / c ^ 2 + (b - b₀) ^ 2 / c ^ 2))
          = a₀ ^ 2 * (c ^ 2 / c₀ ^ 2) *
              (Real.exp (-1) * Real.exp (c₀ ^ 2 / c ^ 2 + (b - b₀) ^ 2 / c ^ 2)) := by
            field_simp [hne_c₀, hne_c]
        _ = a₀ ^ 2 * ((c₀ ^ 2 / c ^ 2)⁻¹ * Real.exp (c₀ ^ 2 / c ^ 2 - 1) *
              Real.exp ((b - b₀) ^ 2 / c ^ 2)) := by
            rw [hexp, inv_div]; ring
    have hR : a ^ 2 / c ^ 2 * Real.exp (-(c₀ ^ 2 / c ^ 2) - (b - b₀) ^ 2 / c ^ 2) *
        (c ^ 2 * Real.exp (t + (b - b₀) ^ 2 / c ^ 2)) = a ^ 2 := by
      dsimp only [t]
      have hexp : Real.exp (-(c₀ ^ 2 / c ^ 2) - (b - b₀) ^ 2 / c ^ 2) *
          Real.exp (c₀ ^ 2 / c ^ 2 + (b - b₀) ^ 2 / c ^ 2) = 1 := by
        rw [← Real.exp_add]
        have : -(c₀ ^ 2 / c ^ 2) - (b - b₀) ^ 2 / c ^ 2 + (c₀ ^ 2 / c ^ 2 + (b - b₀) ^ 2 / c ^ 2) = 0 := by ring
        rw [this, Real.exp_zero]
      calc _ = a ^ 2 / c ^ 2 * c ^ 2 *
            (Real.exp (-(c₀ ^ 2 / c ^ 2) - (b - b₀) ^ 2 / c ^ 2) *
             Real.exp (c₀ ^ 2 / c ^ 2 + (b - b₀) ^ 2 / c ^ 2)) := by ring
        _ = a ^ 2 := by rw [hexp, mul_one]; field_simp [hne_c]
    rw [hL, hR] at hmul
    exact hmul
  have hF1 : 1 ≤ F1 := by
    dsimp only [F1]
    have hle : t ≤ Real.exp (t - 1) := by linarith [Real.add_one_le_exp (t - 1)]
    calc (1 : ℝ) = t⁻¹ * t := (inv_mul_cancel₀ (ne_of_gt ht_pos)).symm
      _ ≤ t⁻¹ * Real.exp (t - 1) := mul_le_mul_of_nonneg_left hle (le_of_lt (inv_pos.mpr ht_pos))
  have hF2 : 1 ≤ F2 := Real.one_le_exp (by positivity)
  have hF12 : 1 ≤ F1 * F2 := one_le_mul_of_one_le_of_one_le hF1 hF2
  have ha_sq : a₀ ^ 2 ≤ a ^ 2 := le_trans (le_mul_of_one_le_right (sq_nonneg a₀) hF12) hkey
  refine ⟨(sq_le_sq₀ (le_of_lt ha₀) (le_of_lt ha)).mp ha_sq, ?_⟩
  intro ha_eq
  rw [ha_eq] at hkey
  have hF12_le : F1 * F2 ≤ 1 :=
    le_of_mul_le_mul_left (by simpa only [mul_one] using hkey) (sq_pos_of_pos ha₀)
  have hF1_eq : F1 = 1 :=
    le_antisymm (le_trans (le_mul_of_one_le_right (by linarith) hF2) hF12_le) hF1
  have hF2_eq : F2 = 1 :=
    le_antisymm (le_trans (le_mul_of_one_le_left (by linarith) hF1) hF12_le) hF2
  have hb_eq : b = b₀ := by
    dsimp only [F2] at hF2_eq
    have h0 : (b - b₀) ^ 2 / c ^ 2 = 0 := Real.exp_injective (by rw [hF2_eq, Real.exp_zero])
    have hsq0 : (b - b₀) ^ 2 = 0 := (div_eq_zero_iff.mp h0).resolve_right (ne_of_gt (sq_pos_of_pos hc))
    have : b - b₀ = 0 := sq_eq_zero_iff.mp hsq0
    linarith
  have hc_eq : c = c₀ := by
    dsimp only [F1] at hF1_eq
    have hexp_eq : Real.exp (t - 1) = t := by
      have := congrArg (t * ·) hF1_eq
      rw [← mul_assoc, mul_inv_cancel₀ (ne_of_gt ht_pos), one_mul, mul_one] at this
      exact this
    have ht1 : t = 1 := by
      by_contra hne
      have hne0 : t - 1 ≠ 0 := sub_ne_zero.mpr hne
      have hlt : t - 1 + 1 < Real.exp (t - 1) := Real.add_one_lt_exp hne0
      linarith
    dsimp only [t] at ht1
    have hcsq : c₀ ^ 2 = c ^ 2 := (div_eq_one_iff_eq (ne_of_gt (sq_pos_of_pos hc))).mp ht1
    exact ((sq_eq_sq₀ (le_of_lt hc₀) (le_of_lt hc)).mp hcsq).symm
  exact ⟨hb_eq, hc_eq⟩
