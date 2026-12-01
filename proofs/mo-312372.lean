import OMAStatements.S_mo_312372
import Mathlib

open OMA.S_mo_312372 MeasureTheory Set

private lemma integral_exp_neg_mul_sq_add_mul {α : ℝ} (hα : 0 < α) (β : ℝ) :
    ∫ x : ℝ, Real.exp (-α * x ^ 2 + β * x) =
      Real.exp (β ^ 2 / (4 * α)) * √(Real.pi / α) := by
  have hα0 : α ≠ 0 := ne_of_gt hα
  have hrewrite :
      (fun x : ℝ => Real.exp (-α * x ^ 2 + β * x)) =
        fun x : ℝ => Real.exp (β ^ 2 / (4 * α)) * Real.exp (-α * (x - β / (2 * α)) ^ 2) := by
    ext x
    rw [← Real.exp_add]
    congr 1
    field_simp
    ring
  rw [hrewrite, integral_const_mul,
    MeasureTheory.integral_sub_right_eq_self (fun x : ℝ => Real.exp (-α * x ^ 2)) (β / (2 * α)),
    integral_gaussian]

private lemma setIntegral_Ioo_zero_two_pi_eq_Ioo_neg_pi_pi {h : ℝ → ℝ}
    (hh : Function.Periodic h (2 * Real.pi)) :
    ∫ θ in Set.Ioo (0 : ℝ) (2 * Real.pi), h θ = ∫ θ in Set.Ioo (-Real.pi) Real.pi, h θ := by
  have h1 : ∫ θ in Set.Ioo (0 : ℝ) (2 * Real.pi), h θ = ∫ θ in (0 : ℝ)..(2 * Real.pi), h θ := by
    rw [intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi),
      MeasureTheory.integral_Ioc_eq_integral_Ioo]
  have h2 : ∫ θ in Set.Ioo (-Real.pi) Real.pi, h θ = ∫ θ in (-Real.pi)..Real.pi, h θ := by
    rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : -Real.pi ≤ Real.pi),
      MeasureTheory.integral_Ioc_eq_integral_Ioo]
  rw [h1, h2]
  have hper := hh.intervalIntegral_add_eq (0 : ℝ) (-Real.pi)
  have heq1 : (0 : ℝ) + 2 * Real.pi = 2 * Real.pi := by ring
  have heq2 : -Real.pi + 2 * Real.pi = Real.pi := by ring
  rw [heq1, heq2] at hper
  exact hper

private lemma integrableOn_polar_gaussian {α : ℝ} (hα : 0 < α) (β₁ β₂ : ℝ) :
    IntegrableOn
      (fun p : ℝ × ℝ =>
        p.1 * Real.exp
          (-α * (p.1 * Real.cos p.2) ^ 2 + β₁ * (p.1 * Real.cos p.2) +
            (-α * (p.1 * Real.sin p.2) ^ 2 + β₂ * (p.1 * Real.sin p.2))))
      (Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi) := by
  set M : ℝ := |β₁| + |β₂|
  have hM : 0 ≤ M := by positivity
  have hdom_r : IntegrableOn (fun r : ℝ => Real.exp (M ^ 2 / (2 * α)) * (r * Real.exp (-(α / 2) * r ^ 2)))
      (Set.Ioi (0 : ℝ)) := by
    exact ((integrable_mul_exp_neg_mul_sq (by linarith : 0 < α / 2)).const_mul
      (Real.exp (M ^ 2 / (2 * α)))).integrableOn
  have hdom_θ : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Set.Ioo (-Real.pi) Real.pi) := by
    exact integrableOn_const (by simp [Real.volume_Ioo])
  have hdom : IntegrableOn
      (fun p : ℝ × ℝ =>
        (Real.exp (M ^ 2 / (2 * α)) * (p.1 * Real.exp (-(α / 2) * p.1 ^ 2))) * (1 : ℝ))
      (Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi) := by
    have hprod := hdom_r.integrable.mul_prod hdom_θ.integrable
    simpa [IntegrableOn, Measure.volume_eq_prod, Measure.prod_restrict] using hprod
  refine hdom.mono' ?_ ?_
  · exact Continuous.aestronglyMeasurable (by fun_prop)
  · filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioo)] with p hp
    rcases hp with ⟨hr, _⟩
    have hr0 : 0 < p.1 := hr
    rw [Real.norm_of_nonneg (mul_nonneg hr0.le (Real.exp_nonneg _)), mul_one]
    have hlin : β₁ * (p.1 * Real.cos p.2) + β₂ * (p.1 * Real.sin p.2) ≤ M * p.1 := by
      have h1 : β₁ * (p.1 * Real.cos p.2) ≤ |β₁| * p.1 := by
        calc β₁ * (p.1 * Real.cos p.2)
            ≤ |β₁ * (p.1 * Real.cos p.2)| := le_abs_self _
          _ = |β₁| * (p.1 * |Real.cos p.2|) := by
              rw [abs_mul, abs_mul, abs_of_pos hr0]
          _ ≤ |β₁| * (p.1 * 1) := by
              gcongr
              exact Real.abs_cos_le_one p.2
          _ = |β₁| * p.1 := by ring
      have h2 : β₂ * (p.1 * Real.sin p.2) ≤ |β₂| * p.1 := by
        calc β₂ * (p.1 * Real.sin p.2)
            ≤ |β₂ * (p.1 * Real.sin p.2)| := le_abs_self _
          _ = |β₂| * (p.1 * |Real.sin p.2|) := by
              rw [abs_mul, abs_mul, abs_of_pos hr0]
          _ ≤ |β₂| * (p.1 * 1) := by
              gcongr
              exact Real.abs_sin_le_one p.2
          _ = |β₂| * p.1 := by ring
      dsimp only [M]
      linarith
    have hcs : (p.1 * Real.cos p.2) ^ 2 + (p.1 * Real.sin p.2) ^ 2 = p.1 ^ 2 := by
      calc (p.1 * Real.cos p.2) ^ 2 + (p.1 * Real.sin p.2) ^ 2
          = p.1 ^ 2 * (Real.cos p.2 ^ 2 + Real.sin p.2 ^ 2) := by ring
        _ = p.1 ^ 2 * 1 := by rw [Real.cos_sq_add_sin_sq]
        _ = p.1 ^ 2 := mul_one _
    have hquad : M * p.1 ≤ (α / 2) * p.1 ^ 2 + M ^ 2 / (2 * α) := by
      have hsq : 0 ≤ (α * p.1 - M) ^ 2 / (2 * α) := by positivity
      have hα0 : α ≠ 0 := ne_of_gt hα
      have hid : (α / 2) * p.1 ^ 2 + M ^ 2 / (2 * α) - M * p.1 = (α * p.1 - M) ^ 2 / (2 * α) := by
        field_simp
        ring
      linarith
    have hexp_le :
        -α * (p.1 * Real.cos p.2) ^ 2 + β₁ * (p.1 * Real.cos p.2) +
          (-α * (p.1 * Real.sin p.2) ^ 2 + β₂ * (p.1 * Real.sin p.2)) ≤
        M ^ 2 / (2 * α) + -(α / 2) * p.1 ^ 2 := by
      have hsum :
          -α * (p.1 * Real.cos p.2) ^ 2 + β₁ * (p.1 * Real.cos p.2) +
            (-α * (p.1 * Real.sin p.2) ^ 2 + β₂ * (p.1 * Real.sin p.2)) =
          -α * p.1 ^ 2 + (β₁ * (p.1 * Real.cos p.2) + β₂ * (p.1 * Real.sin p.2)) := by
        nlinarith [hcs]
      linarith
    calc p.1 * Real.exp
            (-α * (p.1 * Real.cos p.2) ^ 2 + β₁ * (p.1 * Real.cos p.2) +
              (-α * (p.1 * Real.sin p.2) ^ 2 + β₂ * (p.1 * Real.sin p.2)))
        ≤ p.1 * Real.exp (M ^ 2 / (2 * α) + -(α / 2) * p.1 ^ 2) := by
          gcongr
      _ = Real.exp (M ^ 2 / (2 * α)) * (p.1 * Real.exp (-(α / 2) * p.1 ^ 2)) := by
          rw [Real.exp_add]
          ring

theorem OMA.solution : type_of% @OMA.S_mo_312372.main := by
  intro N rc Y θ_c C₀ σ σ_A hσ hσ_A
  set W : ℂ := Y * Complex.exp (-θ_c * Complex.I)
  set α : ℝ := (N : ℝ) / (2 * σ ^ 2) + 1 / (2 * σ_A ^ 2)
  set β₁ : ℝ := W.re / σ ^ 2
  set β₂ : ℝ := -W.im / σ ^ 2
  set K : ℝ := C₀ * Real.exp (-(1 / (2 * σ ^ 2)) * ∑ k : Fin N, ‖rc k‖ ^ 2)
  have hα : 0 < α := by positivity
  have hσ2 : 0 < σ ^ 2 := by positivity
  have hσA2 : 0 < σ_A ^ 2 := by positivity
  have hden : 0 < (N : ℝ) * σ_A ^ 2 + σ ^ 2 := by positivity
  set f : ℝ × ℝ → ℝ := fun p =>
    Real.exp (-α * p.1 ^ 2 + β₁ * p.1 + (-α * p.2 ^ 2 + β₂ * p.2))
  have hintegrand :
      ∀ r ∈ Set.Ioi (0 : ℝ),
        (r / σ_A ^ 2 * Real.exp (-r ^ 2 / (2 * σ_A ^ 2))) *
          (∫ θ_A in Set.Ioo (0 : ℝ) (2 * Real.pi),
            (1 / (2 * Real.pi)) *
              (C₀ * Real.exp (-(1 / (2 * σ ^ 2)) *
                Z rc Y θ_c (r * Complex.exp (θ_A * Complex.I))))) =
        (K / (2 * Real.pi * σ_A ^ 2)) *
          (∫ θ_A in Set.Ioo (-Real.pi) Real.pi, r * f (polarCoord.symm (r, θ_A))) := by
    intro r hr
    have hr0 : 0 < r := hr
    have hinner :
        ∀ θ_A : ℝ,
          (r / σ_A ^ 2 * Real.exp (-r ^ 2 / (2 * σ_A ^ 2))) *
            ((1 / (2 * Real.pi)) *
              (C₀ * Real.exp (-(1 / (2 * σ ^ 2)) *
                Z rc Y θ_c (r * Complex.exp (θ_A * Complex.I))))) =
          (K / (2 * Real.pi * σ_A ^ 2)) * (r * f (polarCoord.symm (r, θ_A))) := by
      intro θ_A
      have hnormA : ‖(r : ℂ) * Complex.exp (θ_A * Complex.I)‖ = r := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le,
          Complex.norm_exp_ofReal_mul_I, mul_one]
      have hre :
          (Y * ((r : ℂ) * Complex.exp (θ_A * Complex.I)) * Complex.exp (-θ_c * Complex.I)).re =
            W.re * (r * Real.cos θ_A) - W.im * (r * Real.sin θ_A) := by
        have hmul :
            Y * ((r : ℂ) * Complex.exp (θ_A * Complex.I)) * Complex.exp (-θ_c * Complex.I) =
              W * ((r : ℂ) * Complex.exp (θ_A * Complex.I)) := by
          dsimp only [W]
          ring
        rw [hmul, Complex.mul_re, Complex.exp_mul_I]
        simp [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.cos_ofReal_re, Complex.cos_ofReal_im,
          Complex.sin_ofReal_re, Complex.sin_ofReal_im]
      have hcs : (r * Real.cos θ_A) ^ 2 + (r * Real.sin θ_A) ^ 2 = r ^ 2 := by
        calc (r * Real.cos θ_A) ^ 2 + (r * Real.sin θ_A) ^ 2
            = r ^ 2 * (Real.cos θ_A ^ 2 + Real.sin θ_A ^ 2) := by ring
          _ = r ^ 2 * 1 := by rw [Real.cos_sq_add_sin_sq]
          _ = r ^ 2 := mul_one _
      have hZ :
          Z rc Y θ_c (r * Complex.exp (θ_A * Complex.I)) =
            (∑ k : Fin N, ‖rc k‖ ^ 2) -
              2 * (W.re * (r * Real.cos θ_A) - W.im * (r * Real.sin θ_A)) + (N : ℝ) * r ^ 2 := by
        unfold Z
        rw [hre, hnormA]
        simp [Finset.sum_const, nsmul_eq_mul]
      rw [hZ]
      have hsymm : polarCoord.symm (r, θ_A) = (r * Real.cos θ_A, r * Real.sin θ_A) := rfl
      rw [hsymm]
      dsimp only [f, K]
      have hexp :
          Real.exp (-r ^ 2 / (2 * σ_A ^ 2)) *
            Real.exp (-(1 / (2 * σ ^ 2)) *
              ((∑ k : Fin N, ‖rc k‖ ^ 2) -
                2 * (W.re * (r * Real.cos θ_A) - W.im * (r * Real.sin θ_A)) + (N : ℝ) * r ^ 2)) =
          Real.exp (-(1 / (2 * σ ^ 2)) * ∑ k : Fin N, ‖rc k‖ ^ 2) *
            Real.exp
              (-α * (r * Real.cos θ_A) ^ 2 + β₁ * (r * Real.cos θ_A) +
                (-α * (r * Real.sin θ_A) ^ 2 + β₂ * (r * Real.sin θ_A))) := by
        rw [← Real.exp_add, ← Real.exp_add]
        congr 1
        dsimp only [α, β₁, β₂]
        have hσ0 : σ ≠ 0 := ne_of_gt hσ
        have hσA0 : σ_A ≠ 0 := ne_of_gt hσ_A
        field_simp
        nlinarith [hcs]
      calc (r / σ_A ^ 2 * Real.exp (-r ^ 2 / (2 * σ_A ^ 2))) *
            ((1 / (2 * Real.pi)) *
              (C₀ * Real.exp (-(1 / (2 * σ ^ 2)) *
                ((∑ k : Fin N, ‖rc k‖ ^ 2) -
                  2 * (W.re * (r * Real.cos θ_A) - W.im * (r * Real.sin θ_A)) + (N : ℝ) * r ^ 2))))
          = (C₀ * r / (2 * Real.pi * σ_A ^ 2)) *
              (Real.exp (-r ^ 2 / (2 * σ_A ^ 2)) *
                Real.exp (-(1 / (2 * σ ^ 2)) *
                  ((∑ k : Fin N, ‖rc k‖ ^ 2) -
                    2 * (W.re * (r * Real.cos θ_A) - W.im * (r * Real.sin θ_A)) + (N : ℝ) * r ^ 2))) := by
            ring
        _ = (C₀ * r / (2 * Real.pi * σ_A ^ 2)) *
              (Real.exp (-(1 / (2 * σ ^ 2)) * ∑ k : Fin N, ‖rc k‖ ^ 2) *
                Real.exp
                  (-α * (r * Real.cos θ_A) ^ 2 + β₁ * (r * Real.cos θ_A) +
                    (-α * (r * Real.sin θ_A) ^ 2 + β₂ * (r * Real.sin θ_A)))) := by
            rw [hexp]
        _ = (C₀ * Real.exp (-(1 / (2 * σ ^ 2)) * ∑ k : Fin N, ‖rc k‖ ^ 2) / (2 * Real.pi * σ_A ^ 2)) *
              (r * Real.exp
                (-α * (r * Real.cos θ_A) ^ 2 + β₁ * (r * Real.cos θ_A) +
                  (-α * (r * Real.sin θ_A) ^ 2 + β₂ * (r * Real.sin θ_A)))) := by
            ring
    rw [← integral_const_mul]
    have hfun :
        (fun θ_A : ℝ =>
          (r / σ_A ^ 2 * Real.exp (-r ^ 2 / (2 * σ_A ^ 2))) *
            ((1 / (2 * Real.pi)) *
              (C₀ * Real.exp (-(1 / (2 * σ ^ 2)) *
                Z rc Y θ_c (r * Complex.exp (θ_A * Complex.I)))))) =
        fun θ_A : ℝ => (K / (2 * Real.pi * σ_A ^ 2)) * (r * f (polarCoord.symm (r, θ_A))) :=
      funext hinner
    rw [hfun, integral_const_mul]
    congr 1
    apply setIntegral_Ioo_zero_two_pi_eq_Ioo_neg_pi_pi
    intro θ_A
    dsimp only
    have hsymm : polarCoord.symm (r, θ_A + 2 * Real.pi) = polarCoord.symm (r, θ_A) := by
      change (r * Real.cos (θ_A + 2 * Real.pi), r * Real.sin (θ_A + 2 * Real.pi)) =
        (r * Real.cos θ_A, r * Real.sin θ_A)
      rw [Real.cos_add_two_pi, Real.sin_add_two_pi]
    rw [hsymm]
  rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi hintegrand, integral_const_mul]
  have hint_prod :
      IntegrableOn (fun p : ℝ × ℝ => p.1 * f (polarCoord.symm p))
        (Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi) :=
    integrableOn_polar_gaussian hα β₁ β₂
  have hfubini :
      ∫ r in Set.Ioi (0 : ℝ), ∫ θ_A in Set.Ioo (-Real.pi) Real.pi, r * f (polarCoord.symm (r, θ_A)) =
        ∫ p in polarCoord.target, p.1 • f (polarCoord.symm p) := by
    have htgt : polarCoord.target = Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi := rfl
    rw [htgt]
    simp only [smul_eq_mul]
    rw [Measure.volume_eq_prod]
    symm
    exact MeasureTheory.setIntegral_prod (fun p : ℝ × ℝ => p.1 * f (polarCoord.symm p))
      (by rwa [← Measure.volume_eq_prod])
  rw [hfubini, integral_comp_polarCoord_symm]
  have hprod_mul :
      ∫ p : ℝ × ℝ, f p =
        (∫ x : ℝ, Real.exp (-α * x ^ 2 + β₁ * x)) * (∫ y : ℝ, Real.exp (-α * y ^ 2 + β₂ * y)) := by
    have hsplit : f = fun p : ℝ × ℝ =>
        Real.exp (-α * p.1 ^ 2 + β₁ * p.1) * Real.exp (-α * p.2 ^ 2 + β₂ * p.2) := by
      ext p
      dsimp only [f]
      rw [Real.exp_add]
    rw [hsplit]
    exact MeasureTheory.integral_prod_mul (fun x : ℝ => Real.exp (-α * x ^ 2 + β₁ * x))
      (fun y : ℝ => Real.exp (-α * y ^ 2 + β₂ * y))
  rw [hprod_mul, integral_exp_neg_mul_sq_add_mul hα β₁, integral_exp_neg_mul_sq_add_mul hα β₂]
  have hsqrt : √(Real.pi / α) * √(Real.pi / α) = Real.pi / α :=
    Real.mul_self_sqrt (by positivity)
  have hWnorm : W.re ^ 2 + W.im ^ 2 = ‖Y‖ ^ 2 := by
    have h1 : W.re ^ 2 + W.im ^ 2 = ‖W‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      ring
    have h2 : ‖W‖ = ‖Y‖ := by
      dsimp only [W]
      rw [norm_mul, ← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I, mul_one]
    rw [h1, h2]
  have hexp_eq :
      Real.exp (β₁ ^ 2 / (4 * α)) * Real.exp (β₂ ^ 2 / (4 * α)) =
        Real.exp ((σ_A ^ 2 / ((N : ℝ) * σ_A ^ 2 + σ ^ 2)) / (2 * σ ^ 2) * ‖Y‖ ^ 2) := by
    rw [← Real.exp_add]
    congr 1
    dsimp only [α, β₁, β₂]
    have hσ0 : σ ≠ 0 := ne_of_gt hσ
    have hσA0 : σ_A ≠ 0 := ne_of_gt hσ_A
    have hden0 : (N : ℝ) * σ_A ^ 2 + σ ^ 2 ≠ 0 := ne_of_gt hden
    field_simp
    nlinarith [hWnorm]
  have hcoef :
      (K / (2 * Real.pi * σ_A ^ 2)) * (Real.pi / α) =
        C₀ * (σ ^ 2 / ((N : ℝ) * σ_A ^ 2 + σ ^ 2)) *
          Real.exp (-(1 / (2 * σ ^ 2)) * ∑ k : Fin N, ‖rc k‖ ^ 2) := by
    dsimp only [K, α]
    have hσ0 : σ ≠ 0 := ne_of_gt hσ
    have hσA0 : σ_A ≠ 0 := ne_of_gt hσ_A
    have hden0 : (N : ℝ) * σ_A ^ 2 + σ ^ 2 ≠ 0 := ne_of_gt hden
    have hpi0 : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
    field_simp
  calc (K / (2 * Real.pi * σ_A ^ 2)) *
        ((Real.exp (β₁ ^ 2 / (4 * α)) * √(Real.pi / α)) *
          (Real.exp (β₂ ^ 2 / (4 * α)) * √(Real.pi / α)))
      = ((K / (2 * Real.pi * σ_A ^ 2)) * (√(Real.pi / α) * √(Real.pi / α))) *
          (Real.exp (β₁ ^ 2 / (4 * α)) * Real.exp (β₂ ^ 2 / (4 * α))) := by ring
    _ = ((K / (2 * Real.pi * σ_A ^ 2)) * (Real.pi / α)) *
          Real.exp ((σ_A ^ 2 / ((N : ℝ) * σ_A ^ 2 + σ ^ 2)) / (2 * σ ^ 2) * ‖Y‖ ^ 2) := by
        rw [hsqrt, hexp_eq]
    _ = (C₀ * (σ ^ 2 / ((N : ℝ) * σ_A ^ 2 + σ ^ 2)) *
          Real.exp (-(1 / (2 * σ ^ 2)) * ∑ k : Fin N, ‖rc k‖ ^ 2)) *
          Real.exp ((σ_A ^ 2 / ((N : ℝ) * σ_A ^ 2 + σ ^ 2)) / (2 * σ ^ 2) * ‖Y‖ ^ 2) := by
        rw [hcoef]
