import OMAStatements.S_arxiv_1909_02546
import Mathlib

open OMA.S_arxiv_1909_02546 MeasureTheory ProbabilityTheory

private lemma hasDerivAt_tanh_real (x : ℝ) :
    HasDerivAt Real.tanh (1 - Real.tanh x ^ 2) x := by
  have hcosh_ne : Real.cosh x ≠ 0 := (Real.cosh_pos x).ne'
  have hfun : Real.tanh = fun s => Real.sinh s / Real.cosh s := by
    ext s; exact Real.tanh_eq_sinh_div_cosh s
  rw [hfun]
  have hd := (Real.hasDerivAt_sinh x).div (Real.hasDerivAt_cosh x) hcosh_ne
  refine hd.congr_deriv ?_
  rw [← hfun, Real.tanh_eq_sinh_div_cosh]
  have hcs := Real.cosh_sq_sub_sinh_sq x
  field_simp [hcosh_ne]
  linear_combination -hcs

theorem OMA.solution : type_of% @OMA.S_arxiv_1909_02546.main := by
  constructor
  · intro θ z T hθ
    have hθ_ne : θ ≠ 0 := hθ.ne'
    have hτ : ∀ t : ℝ, HasDerivAt (fun s : ℝ => θ * (T - s)) (-θ) t := by
      intro t
      have h1 : HasDerivAt (fun s : ℝ => T - s) (-1) t :=
        ((hasDerivAt_const t T).sub (hasDerivAt_id t)).congr_deriv (by ring)
      exact (h1.const_mul θ).congr_deriv (by ring)
    have htanh_τ : ∀ t : ℝ,
        HasDerivAt (fun s : ℝ => Real.tanh (θ * (T - s)))
          ((1 - Real.tanh (θ * (T - t)) ^ 2) * (-θ)) t := fun t =>
      (hasDerivAt_tanh_real (θ * (T - t))).comp t (hτ t)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro t
      exact ((htanh_τ t).const_mul θ).congr_deriv (by unfold Vf; ring)
    · intro t
      exact ((htanh_τ t).const_mul (z / θ)).congr_deriv (by unfold Vf bf; field_simp [hθ_ne]; ring)
    · intro t
      have h2γ : (fun s : ℝ => 2 * γf θ z T s) =
          fun s => Real.log (Real.cosh (θ * (T - s))) +
            z ^ 2 / θ ^ 3 * (-(θ * (T - s)) + Real.tanh (θ * (T - s))) := by
        ext s; unfold γf; ring
      rw [h2γ]
      have hcosh : HasDerivAt (fun s : ℝ => Real.cosh (θ * (T - s)))
          (Real.sinh (θ * (T - t)) * (-θ)) t :=
        HasDerivAt.comp t (Real.hasDerivAt_cosh (θ * (T - t))) (hτ t)
      have hlog : HasDerivAt (fun s : ℝ => Real.log (Real.cosh (θ * (T - s))))
          (Real.sinh (θ * (T - t)) * (-θ) / Real.cosh (θ * (T - t))) t :=
        hcosh.log (Real.cosh_pos _).ne'
      have hinner : HasDerivAt (fun s : ℝ => -(θ * (T - s)) + Real.tanh (θ * (T - s)))
          (-(-θ) + (1 - Real.tanh (θ * (T - t)) ^ 2) * (-θ)) t :=
        (hτ t).neg.add (htanh_τ t)
      have hterm2 := hinner.const_mul (z ^ 2 / θ ^ 3)
      refine (hlog.add hterm2).congr_deriv ?_
      unfold Vf bf
      rw [Real.tanh_eq_sinh_div_cosh]
      have hcosh_ne : Real.cosh (θ * (T - t)) ≠ 0 := (Real.cosh_pos _).ne'
      field_simp [hθ_ne, hcosh_ne]
      ring
    · simp [Vf]
    · simp [bf]
    · simp [γf]
  · intro θ T hθ hT
    have hθ_ne : θ ≠ 0 := hθ.ne'
    have hT_ne : T ≠ 0 := hT.ne'
    have hv_pos : 0 < θ ^ 2 / T := div_pos (sq_pos_of_pos hθ) hT
    let v : NNReal := (θ ^ 2 / T).toNNReal
    have hv_coe : (v : ℝ) = θ ^ 2 / T := Real.coe_toNNReal _ hv_pos.le
    have hv_ne : v ≠ 0 := by
      intro h0
      have : (v : ℝ) = 0 := by simp [h0]
      linarith
    rw [gaussianReal_of_var_ne_zero 0 hv_ne,
      integral_withDensity_eq_integral_toReal_smul (measurable_gaussianPDF 0 v)
        (Filter.Eventually.of_forall fun _ => gaussianPDF_lt_top)]
    have hpdf : ∀ z : ℝ, (gaussianPDF 0 v z).toReal = gaussianPDFReal 0 v z := fun z =>
      ENNReal.toReal_ofReal (gaussianPDFReal_nonneg 0 v z)
    simp_rw [hpdf, smul_eq_mul]
    set u : ℝ := θ * T
    have hu_pos : 0 < u := mul_pos hθ hT
    have hsinh_pos : 0 < Real.sinh u := Real.sinh_pos_iff.mpr hu_pos
    have hcosh_pos : 0 < Real.cosh u := Real.cosh_pos u
    have htanh_pos : 0 < Real.tanh u := by
      rw [Real.tanh_eq_sinh_div_cosh]
      exact div_pos hsinh_pos hcosh_pos
    let b : ℝ := Real.tanh u / (2 * θ ^ 3)
    have hb_pos : 0 < b := div_pos htanh_pos (by positivity)
    let C : ℝ := (Real.sqrt (2 * Real.pi * (θ ^ 2 / T)))⁻¹ * (Real.sqrt (Real.cosh u))⁻¹
    have hintegrand : ∀ z : ℝ,
        gaussianPDFReal 0 v z * Real.exp (-(γf θ z T 0)) = C * Real.exp (-b * z ^ 2) := by
      intro z
      unfold gaussianPDFReal γf
      rw [hv_coe, sub_zero, sub_zero]
      have hlog_exp : Real.exp (-(Real.log (Real.cosh u) / 2)) = (Real.sqrt (Real.cosh u))⁻¹ := by
        rw [Real.exp_neg, Real.sqrt_eq_rpow, Real.rpow_def_of_pos hcosh_pos]
        congr 1
        ring
      have hsplit : Real.exp (-((Real.log (Real.cosh u) +
          z ^ 2 / θ ^ 3 * (-u + Real.tanh u)) / 2)) =
          (Real.sqrt (Real.cosh u))⁻¹ *
            Real.exp (-(z ^ 2 / θ ^ 3 * (-u + Real.tanh u) / 2)) := by
        rw [← hlog_exp, ← Real.exp_add]
        congr 1
        ring
      change (Real.sqrt (2 * Real.pi * (θ ^ 2 / T)))⁻¹ *
          Real.exp (-z ^ 2 / (2 * (θ ^ 2 / T))) *
          Real.exp (-((Real.log (Real.cosh u) + z ^ 2 / θ ^ 3 * (-u + Real.tanh u)) / 2)) = _
      rw [hsplit]
      have hexp_comb : Real.exp (-z ^ 2 / (2 * (θ ^ 2 / T))) *
          Real.exp (-(z ^ 2 / θ ^ 3 * (-u + Real.tanh u) / 2)) = Real.exp (-b * z ^ 2) := by
        rw [← Real.exp_add]
        congr 1
        dsimp only [b, u]
        field_simp [hθ_ne, hT_ne]
        ring
      dsimp only [C]
      calc (Real.sqrt (2 * Real.pi * (θ ^ 2 / T)))⁻¹ * Real.exp (-z ^ 2 / (2 * (θ ^ 2 / T))) *
            ((Real.sqrt (Real.cosh u))⁻¹ * Real.exp (-(z ^ 2 / θ ^ 3 * (-u + Real.tanh u) / 2)))
          = (Real.sqrt (2 * Real.pi * (θ ^ 2 / T)))⁻¹ * (Real.sqrt (Real.cosh u))⁻¹ *
            (Real.exp (-z ^ 2 / (2 * (θ ^ 2 / T))) *
              Real.exp (-(z ^ 2 / θ ^ 3 * (-u + Real.tanh u) / 2))) := by ring
        _ = (Real.sqrt (2 * Real.pi * (θ ^ 2 / T)))⁻¹ * (Real.sqrt (Real.cosh u))⁻¹ *
            Real.exp (-b * z ^ 2) := by rw [hexp_comb]
    simp_rw [hintegrand]
    rw [integral_const_mul, integral_gaussian b]
    have hrhs_pos : 0 < Real.sqrt (u / Real.sinh u) :=
      Real.sqrt_pos.mpr (div_pos hu_pos hsinh_pos)
    have hsq_eq : (C * Real.sqrt (Real.pi / b)) ^ 2 = (Real.sqrt (u / Real.sinh u)) ^ 2 := by
      dsimp only [C]
      rw [mul_pow, mul_pow, inv_pow, inv_pow,
        Real.sq_sqrt (by positivity), Real.sq_sqrt hcosh_pos.le,
        Real.sq_sqrt (div_pos Real.pi_pos hb_pos).le,
        Real.sq_sqrt (div_pos hu_pos hsinh_pos).le]
      dsimp only [b]
      rw [Real.tanh_eq_sinh_div_cosh]
      have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
      dsimp only [u]
      field_simp [hθ_ne, hT_ne, hpi_ne, hcosh_pos.ne', hsinh_pos.ne']
    have hprod_nn : 0 ≤ C * Real.sqrt (Real.pi / b) := by
      dsimp only [C]; positivity
    nlinarith [hsq_eq, hprod_nn, hrhs_pos]
