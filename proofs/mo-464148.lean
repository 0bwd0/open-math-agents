import OMAStatements.S_mo_464148

namespace MO464148

def discriminant (s : ℝ) : ℝ := 4 + s ^ 2 - 4 * s ^ 3

theorem exists_radius_sq : ∃ R ∈ Set.Ioo (1 : ℝ) 2, discriminant R = 0 := by
  have hc : Continuous discriminant := by unfold discriminant; fun_prop
  have h := intermediate_value_Icc' (a := (1 : ℝ)) (b := 2) (by norm_num)
    hc.continuousOn
  have hzero : (0 : ℝ) ∈ Set.Icc (discriminant 2) (discriminant 1) := by
    norm_num [discriminant]
  obtain ⟨R, hR, h0⟩ := h hzero
  refine ⟨R, ⟨lt_of_le_of_ne hR.1 ?_, lt_of_le_of_ne hR.2 ?_⟩, h0⟩
  · intro he
    rw [← he] at h0
    norm_num [discriminant] at h0
  · intro he
    rw [he] at h0
    norm_num [discriminant] at h0

def radicand (R s : ℝ) : ℝ := 4 * s ^ 2 + (4 * R - 1) * s + 4 * R ^ 2 - R

theorem discriminant_factor {R : ℝ} (hR : discriminant R = 0) (s : ℝ) :
    discriminant s = (R - s) * radicand R s := by
  unfold discriminant radicand at *
  linear_combination hR

theorem radicand_pos {R s : ℝ} (hR : 1 < R) (hs : 0 ≤ s) :
    0 < radicand R s := by
  unfold radicand
  have h := mul_nonneg (show 0 ≤ 4 * R - 1 by linarith) hs
  have h' := mul_pos (show 0 < R by linarith) (show 0 < 4 * R - 1 by linarith)
  nlinarith [sq_nonneg s]

noncomputable def horizontal (R t : ℝ) : ℝ := Real.sqrt R * Real.sin t

noncomputable def ordinate (R t : ℝ) : ℝ :=
  let u := horizontal R t
  (u ^ 2 + Real.sqrt R * Real.cos t * Real.sqrt (radicand R (u ^ 2))) / 2

theorem ordinate_quadratic {R : ℝ} (hR : 1 < R) (hD : discriminant R = 0) (t : ℝ) :
    ordinate R t ^ 2 - horizontal R t ^ 2 * ordinate R t + horizontal R t ^ 6 - 1 = 0 := by
  let u := horizontal R t
  let q := radicand R (u ^ 2)
  let d := Real.sqrt R * Real.cos t * Real.sqrt q
  have hs : (Real.sqrt R) ^ 2 = R := Real.sq_sqrt (by linarith)
  have hq : (Real.sqrt q) ^ 2 = q := Real.sq_sqrt (radicand_pos hR (sq_nonneg u)).le
  have hc : (Real.sqrt R * Real.cos t) ^ 2 = R - u ^ 2 := by
    rw [mul_pow, hs]
    change R * Real.cos t ^ 2 = R - (Real.sqrt R * Real.sin t) ^ 2
    rw [mul_pow, hs]
    nlinarith [congrArg (fun z : ℝ => R * z) (Real.sin_sq_add_cos_sq t)]
  have hd : d ^ 2 = discriminant (u ^ 2) := by
    change (Real.sqrt R * Real.cos t * Real.sqrt q) ^ 2 = _
    rw [mul_pow, hc, hq, discriminant_factor hD]
  change ((u ^ 2 + d) / 2) ^ 2 - u ^ 2 * ((u ^ 2 + d) / 2) + u ^ 6 - 1 = 0
  unfold discriminant at hd
  linear_combination hd / 4

theorem parametrized_heart {R : ℝ} (hR : 1 < R) (hD : discriminant R = 0) (t : ℝ) :
    ((horizontal R t ^ 3) ^ 2 + ordinate R t ^ 2 - 1) ^ 3 =
      (horizontal R t ^ 3) ^ 2 * ordinate R t ^ 3 := by
  let u := horizontal R t
  let y := ordinate R t
  have hq := ordinate_quadratic hR hD t
  have h : (u ^ 3) ^ 2 + y ^ 2 - 1 = u ^ 2 * y := by
    change y ^ 2 - u ^ 2 * y + u ^ 6 - 1 = 0 at hq
    linear_combination hq
  change ((u ^ 3) ^ 2 + y ^ 2 - 1) ^ 3 = (u ^ 3) ^ 2 * y ^ 3
  rw [h]
  ring

private theorem exists_cube (x : ℝ) : ∃ u : ℝ, u ^ 3 = x := by
  let b := |x| + 1
  have hb : 1 ≤ b := by dsimp [b]; linarith [abs_nonneg x]
  have hc : Continuous (fun t : ℝ => t ^ 3) := by fun_prop
  have h := intermediate_value_Icc (a := -b) (b := b) (by linarith) hc.continuousOn
  have hpow : b ≤ b ^ 3 := by
    nlinarith [mul_nonneg (show 0 ≤ b by linarith) (show 0 ≤ b ^ 2 - 1 by nlinarith)]
  obtain ⟨u, _, hu⟩ := h (show x ∈ Set.Icc ((-b)^3) (b^3) by
    constructor
    · have h' := neg_abs_le x
      dsimp [b] at hpow
      dsimp [b]
      nlinarith
    · have h' := le_abs_self x
      dsimp [b] at hpow
      linarith)
  exact ⟨u, hu⟩

private theorem circle_angle {R a b : ℝ} (hR : 0 < R) (h : a^2 + b^2 = R) :
    ∃ t ∈ Set.Icc (-Real.pi) Real.pi,
      Real.sqrt R * Real.cos t = a ∧ Real.sqrt R * Real.sin t = b := by
  let r := Real.sqrt R
  let z : ℂ := ⟨a/r, b/r⟩
  have hr : r ≠ 0 := (Real.sqrt_pos.mpr hR).ne'
  have hrsq : r^2 = R := Real.sq_sqrt hR.le
  have hf : Complex.normSq z = 1 := by
    change (a/r)*(a/r) + (b/r)*(b/r) = 1
    field_simp
    nlinarith
  have hz : ‖z‖ = 1 := by
    have hh := Complex.normSq_eq_norm_sq z
    rw [hf] at hh
    nlinarith [norm_nonneg z]
  have hne : z ≠ 0 := fun hzero => by simp [hzero] at hz
  refine ⟨z.arg, abs_le.mp (Complex.abs_arg_le_pi z), ?_, ?_⟩
  · rw [Complex.cos_arg hne, hz, div_one]
    change r * (a / r) = a
    field_simp
  · rw [Complex.sin_arg, hz, div_one]
    change r * (b / r) = b
    field_simp

theorem heart_covered {R x y : ℝ} (hR : 1 < R) (hD : discriminant R = 0)
    (hxy : (x^2 + y^2 - 1)^3 = x^2 * y^3) :
    ∃ t ∈ Set.Icc (-Real.pi) Real.pi,
      horizontal R t ^ 3 = x ∧ ordinate R t = y := by
  obtain ⟨u, hu⟩ := exists_cube x
  have hcube : (x^2 + y^2 - 1)^3 = (u^2 * y)^3 := by
    rw [hxy, ← hu]
    ring
  have he := (show Function.Injective (fun a : ℝ => a^3) from
    Odd.pow_injective (by decide : Odd (3 : ℕ))) hcube
  rw [← hu] at he
  let q := radicand R (u^2)
  have hq : 0 < q := radicand_pos hR (sq_nonneg u)
  have hs : (Real.sqrt q)^2 = q := Real.sq_sqrt hq.le
  have hsne : Real.sqrt q ≠ 0 := (Real.sqrt_pos.mpr hq).ne'
  let a := (2*y-u^2) / Real.sqrt q
  have hsq : (2*y-u^2)^2 = discriminant (u^2) := by
    unfold discriminant
    linear_combination 4 * he
  have hcircle : a^2 + u^2 = R := by
    change ((2*y-u^2) / Real.sqrt q)^2 + u^2 = R
    rw [div_pow, hs, hsq, discriminant_factor hD]
    change (R-u^2)*q / q + u^2 = R
    rw [mul_div_cancel_right₀ _ hq.ne']
    ring
  obtain ⟨t, ht, hc, hsin⟩ := circle_angle (by linarith : 0 < R) hcircle
  have hh : horizontal R t = u := hsin
  refine ⟨t, ht, by rw [hh, hu], ?_⟩
  unfold ordinate
  rw [hh, hc]
  change (u^2 + ((2*y-u^2) / Real.sqrt q) * Real.sqrt q) / 2 = y
  rw [div_mul_cancel₀ _ hsne]
  ring

open scoped ContDiff in
theorem contDiff_heart {R : ℝ} (hR : 1 < R) :
    ContDiff ℝ ∞ (fun t => (horizontal R t ^ 3, ordinate R t)) := by
  have hh : ContDiff ℝ ∞ (horizontal R) := by
    unfold horizontal
    fun_prop
  have hq : ContDiff ℝ ∞ (fun t => radicand R (horizontal R t ^ 2)) := by
    unfold radicand
    fun_prop
  have hs : ContDiff ℝ ∞ (fun t => Real.sqrt (radicand R (horizontal R t ^ 2))) :=
    hq.sqrt (fun t => (radicand_pos hR (sq_nonneg (horizontal R t))).ne')
  have hc : ContDiff ℝ ∞ (fun t => Real.sqrt R * Real.cos t) := by fun_prop
  have ho : ContDiff ℝ ∞ (ordinate R) := ((hh.pow 2).add (hc.mul hs)).div_const 2
  exact (hh.pow 3).prodMk ho

end MO464148

namespace MO464148

noncomputable def tangentX (R t : ℝ) : ℝ :=
  3 * Real.sqrt R * R * Real.sin t * Real.cos t

noncomputable def tangentY (R t : ℝ) : ℝ :=
  let s := horizontal R t ^ 2
  let q := Real.sqrt (radicand R s)
  R * Real.cos t - Real.sqrt R * q / 2 +
    Real.sqrt R * R * (Real.cos t)^2 * (8*s + 4*R - 1) / (2*q)

theorem hasDerivAt_heart {R : ℝ} (hR : 1 < R) (t : ℝ) :
    HasDerivAt (fun t => (horizontal R t ^ 3, ordinate R t))
      (Real.sin t * tangentX R t, Real.sin t * tangentY R t) t := by
  let r := Real.sqrt R
  let u := horizontal R
  let S := fun t => u t ^ 2
  let Q := fun t => radicand R (S t)
  let q := fun t => Real.sqrt (Q t)
  have hr : r ^ 2 = R := Real.sq_sqrt (by linarith)
  have hU : HasDerivAt u (r * Real.cos t) t :=
    (Real.hasDerivAt_sin t).const_mul r
  have hS : HasDerivAt S (2 * R * Real.sin t * Real.cos t) t := by
    have hc : (2 : ℝ) * u t ^ (2 - 1) * (r * Real.cos t) =
        2 * R * Real.sin t * Real.cos t := by
      change 2 * (r * Real.sin t) ^ (2 - 1) * (r * Real.cos t) = _
      norm_num
      linear_combination (2 * Real.sin t * Real.cos t) * hr
    convert! hU.pow 2 using 1
    exact hc.symm
  have hQ : HasDerivAt Q ((8 * S t + 4 * R - 1) * (2 * R * Real.sin t * Real.cos t)) t := by
    have hp := (((hS.pow 2).const_mul 4).add (hS.const_mul (4*R-1))).add_const (4*R^2-R)
    have hfun : Q = fun x => 4 * (S x)^2 + (4*R-1)*S x + (4*R^2-R) := by
      funext x
      unfold Q radicand
      ring
    rw [hfun]
    convert! hp using 1
    norm_num
    ring
  have hq : HasDerivAt q ((1 / (2 * q t)) *
      ((8 * S t + 4 * R - 1) * (2 * R * Real.sin t * Real.cos t))) t :=
    (Real.hasDerivAt_sqrt (radicand_pos hR (sq_nonneg (u t))).ne').comp t hQ
  have hX : HasDerivAt (fun t => u t ^ 3) (Real.sin t * tangentX R t) t := by
    have hc : (3 : ℝ) * u t ^ (3 - 1) * (r * Real.cos t) =
        Real.sin t * tangentX R t := by
      change 3 * (r * Real.sin t) ^ (3 - 1) * (r * Real.cos t) =
        Real.sin t * (3 * r * R * Real.sin t * Real.cos t)
      norm_num
      linear_combination (3*r*Real.sin t^2*Real.cos t) * hr
    convert! hU.pow 3 using 1
    exact hc.symm
  have hY : HasDerivAt (ordinate R) (Real.sin t * tangentY R t) t := by
    have hh := (hS.add (((Real.hasDerivAt_cos t).const_mul r).mul hq)).div_const 2
    have hcoef :
        (2 * R * Real.sin t * Real.cos t + (r * -Real.sin t * q t +
          r * Real.cos t * (1 / (2 * q t) *
            ((8 * S t + 4 * R - 1) * (2 * R * Real.sin t * Real.cos t))))) / 2 =
        Real.sin t * tangentY R t := by
      change _ = Real.sin t * (R * Real.cos t - r * q t / 2 +
          r * R * (Real.cos t)^2 * (8 * S t + 4*R-1) / (2*q t))
      ring
    rw [← hcoef]
    exact hh
  exact hX.prodMk hY

theorem tangent_ne_zero {R : ℝ} (hR : 1 < R) (t : ℝ) :
    (tangentX R t, tangentY R t) ≠ (0, 0) := by
  intro h
  have hx : tangentX R t = 0 := congrArg Prod.fst h
  have hy : tangentY R t = 0 := congrArg Prod.snd h
  have hR₀ : 0 < R := by linarith
  have hr := Real.sqrt_pos.mpr hR₀
  have hq := Real.sqrt_pos.mpr (radicand_pos hR (sq_nonneg (horizontal R t)))
  by_cases hs : Real.sin t = 0
  · have hc : Real.cos t ^ 2 = 1 := by
      simpa [hs] using Real.sin_sq_add_cos_sq t
    have hcn : Real.cos t ≠ 0 := by
      intro hz
      simp [hz] at hc
    let q := Real.sqrt (radicand R 0)
    have hq₀ : 0 < q := Real.sqrt_pos.mpr (radicand_pos hR (by norm_num))
    have hqs : q ^ 2 = R * (4*R-1) := by
      unfold q
      rw [Real.sq_sqrt (radicand_pos hR (by norm_num)).le]
      unfold radicand
      ring
    have hy' : tangentY R t = R * Real.cos t := by
      unfold tangentY horizontal
      simp only [hs, mul_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), hc, zero_add, mul_one]
      change R * Real.cos t - Real.sqrt R * q / 2 +
        Real.sqrt R * R * (4*R - 1) / (2*q) = R * Real.cos t
      field_simp [hq₀.ne']
      linear_combination -(Real.sqrt R) * hqs
    rw [hy'] at hy
    exact mul_ne_zero hR₀.ne' hcn hy
  · by_cases hc : Real.cos t = 0
    · unfold tangentY at hy
      simp [hc] at hy
      exact hq.ne' (hy.resolve_left hr.ne')
    · unfold tangentX at hx
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hr.ne')
        hR₀.ne') hs) hc hx

open scoped ContDiff in
theorem contDiff_tangent {R : ℝ} (hR : 1 < R) :
    ContDiff ℝ ∞ (fun t => (tangentX R t, tangentY R t)) := by
  let s := fun t => horizontal R t ^ 2
  let q := fun t => Real.sqrt (radicand R (s t))
  have hs : ContDiff ℝ ∞ s := by unfold s horizontal; fun_prop
  have hq₀ : ContDiff ℝ ∞ (fun t => radicand R (s t)) := by unfold radicand; fun_prop
  have hq : ContDiff ℝ ∞ q :=
    hq₀.sqrt (fun t => (radicand_pos hR (sq_nonneg (horizontal R t))).ne')
  have hx : ContDiff ℝ ∞ (tangentX R) := by unfold tangentX; fun_prop
  have hnum : ContDiff ℝ ∞
      (fun t => Real.sqrt R * R * (Real.cos t)^2 * (8*s t + 4*R-1)) := by fun_prop
  have hden : ContDiff ℝ ∞ (fun t => 2 * q t) := by fun_prop
  have hfrac := hnum.div hden (fun t => mul_ne_zero (by norm_num)
    (Real.sqrt_pos.mpr (radicand_pos hR (sq_nonneg (horizontal R t)))).ne')
  have hmain : ContDiff ℝ ∞ (fun t => R * Real.cos t - Real.sqrt R * q t / 2) := by
    fun_prop
  exact hx.prodMk (hmain.add hfrac)

end MO464148

namespace MO464148

open Filter Set
open scoped Topology

private theorem analytic_sqrt_pos {x : ℝ} (hx : 0 < x) : AnalyticAt ℝ Real.sqrt x := by
  let r := Real.sqrt x
  have hr : 0 < r := Real.sqrt_pos.mpr hx
  have hr2 : r^2 = x := Real.sq_sqrt hx.le
  have hs : AnalyticAt ℝ (fun y : ℝ => y^2) r := analyticAt_id.pow 2
  have hd : deriv (fun y : ℝ => y^2) r ≠ 0 := by
    rw [(hasDerivAt_pow 2 r).deriv]
    positivity
  rw [← hr2]
  apply (analyticAt_comp_iff_of_deriv_ne_zero hs hd).mp
  apply analyticAt_id.congr
  filter_upwards [Ioi_mem_nhds hr] with y hy
  exact (Real.sqrt_sq (le_of_lt (show 0 < y from hy))).symm

noncomputable def tangentLength (R t : ℝ) : ℝ :=
  Real.sqrt (tangentX R t ^ 2 + tangentY R t ^ 2)

noncomputable def signedTangentX (R t : ℝ) : ℝ := tangentX R t / tangentLength R t
noncomputable def signedTangentY (R t : ℝ) : ℝ := tangentY R t / tangentLength R t

theorem tangentLength_pos {R : ℝ} (hR : 1 < R) (t : ℝ) :
    0 < tangentLength R t := by
  apply Real.sqrt_pos.mpr
  by_contra! h
  have hx : tangentX R t = 0 := by nlinarith [sq_nonneg (tangentY R t)]
  have hy : tangentY R t = 0 := by nlinarith [sq_nonneg (tangentX R t)]
  exact tangent_ne_zero hR t (Prod.ext hx hy)

theorem signedTangent_unit {R : ℝ} (hR : 1 < R) (t : ℝ) :
    signedTangentX R t ^ 2 + signedTangentY R t ^ 2 = 1 := by
  have hn := (tangentLength_pos hR t).ne'
  unfold signedTangentX signedTangentY
  rw [div_pow, div_pow, ← add_div]
  apply (div_eq_iff (pow_ne_zero _ hn)).mpr
  rw [one_mul]
  unfold tangentLength
  exact (Real.sq_sqrt (by positivity)).symm

theorem analytic_signedTangent {R : ℝ} (hR : 1 < R) (t : ℝ) :
    AnalyticAt ℝ (signedTangentX R) t ∧ AnalyticAt ℝ (signedTangentY R) t := by
  let s := fun t => horizontal R t ^ 2
  let q := fun t => Real.sqrt (radicand R (s t))
  have hs₀ : AnalyticAt ℝ (horizontal R) t := by
    unfold horizontal
    exact analyticAt_const.mul Real.analyticAt_sin
  have hs : AnalyticAt ℝ s t := hs₀.pow 2
  have hrad : AnalyticAt ℝ (fun t => radicand R (s t)) t := by
    unfold radicand
    exact (((analyticAt_const.mul (hs.pow 2)).add (analyticAt_const.mul hs)).add
      analyticAt_const).sub analyticAt_const
  have hqpos : 0 < q t := Real.sqrt_pos.mpr (radicand_pos hR (sq_nonneg (horizontal R t)))
  have hq : AnalyticAt ℝ q t :=
    (analytic_sqrt_pos (radicand_pos hR (sq_nonneg (horizontal R t)))).comp (f := fun z => radicand R (s z)) hrad
  have hx : AnalyticAt ℝ (tangentX R) t := by
    unfold tangentX
    exact (analyticAt_const.mul Real.analyticAt_sin).mul Real.analyticAt_cos
  have hnum : AnalyticAt ℝ
      (fun t => Real.sqrt R * R * (Real.cos t)^2 * (8*s t + 4*R-1)) t :=
    (analyticAt_const.mul (Real.analyticAt_cos.pow 2)).mul
      (((analyticAt_const.mul hs).add analyticAt_const).sub analyticAt_const)
  have hden : AnalyticAt ℝ (fun t => 2 * q t) t := analyticAt_const.mul hq
  have hfrac := hnum.div hden (mul_ne_zero (by norm_num) hqpos.ne')
  have hy : AnalyticAt ℝ (tangentY R) t :=
    ((analyticAt_const.mul Real.analyticAt_cos).sub
      ((analyticAt_const.mul hq).div analyticAt_const (by norm_num))).add hfrac
  have hsum : AnalyticAt ℝ (fun t => tangentX R t^2 + tangentY R t^2) t :=
    (hx.pow 2).add (hy.pow 2)
  have hpos : 0 < tangentX R t^2 + tangentY R t^2 :=
    Real.sqrt_pos.mp (tangentLength_pos hR t)
  have hlen : AnalyticAt ℝ (tangentLength R) t := (analytic_sqrt_pos hpos).comp (f := fun z => tangentX R z^2 + tangentY R z^2) hsum
  exact ⟨hx.div hlen (tangentLength_pos hR t).ne', hy.div hlen (tangentLength_pos hR t).ne'⟩

private theorem finite_deriv_zeros {f : ℝ → ℝ} (hf : ∀ t, AnalyticAt ℝ f t)
    {x y : ℝ} (hne : f x ≠ f y) (a b : ℝ) :
    {t ∈ Icc a b | deriv f t = 0}.Finite := by
  by_contra hinf
  let S := {t ∈ Icc a b | deriv f t = 0}
  have hS : S.Infinite := hinf
  obtain ⟨z, _, hz⟩ := hS.exists_accPt_of_subset_isCompact isCompact_Icc
    (fun _ ht => ht.1)
  have hfreq : ∃ᶠ t in 𝓝[≠] z, deriv f t = 0 :=
    (accPt_iff_frequently_nhdsNE.mp hz).mono (fun _ ht => ht.2)
  have ha : AnalyticOnNhd ℝ (deriv f) univ := fun t _ => (hf t).deriv
  have hall := ha.eqOn_zero_of_preconnected_of_frequently_eq_zero
    isPreconnected_univ (mem_univ z) hfreq
  exact hne (is_const_of_deriv_eq_zero (fun t => (hf t).differentiableAt)
    (fun t => hall (mem_univ t)) x y)

theorem finite_tangentX_deriv_zero {R : ℝ} (hR : 1 < R) (a b : ℝ) :
    {t ∈ Icc a b | deriv (signedTangentX R) t = 0}.Finite := by
  apply finite_deriv_zeros (fun t => (analytic_signedTangent hR t).1)
    (x := 0) (y := Real.pi / 4)
  have hz : signedTangentX R 0 = 0 := by
    simp [signedTangentX, tangentX]
  have hp : 0 < signedTangentX R (Real.pi / 4) := by
    unfold signedTangentX
    apply div_pos _ (tangentLength_pos hR _)
    unfold tangentX
    rw [Real.sin_pi_div_four, Real.cos_pi_div_four]
    have hR₀ : 0 < R := by linarith
    positivity
  rw [hz]
  exact hp.ne

end MO464148

namespace MO464148

open Filter
open scoped RealInnerProductSpace ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

noncomputable def rayLength (P T : E) (C : ℝ) : ℝ :=
  (C^2 - ‖P‖^2) / (2 * (C - ⟪P,T⟫))

theorem rayLength_den_pos {P T : E} {C : ℝ} (hT : ‖T‖ = 1) (hC : ‖P‖ < C) :
    0 < 2 * (C - ⟪P,T⟫) := by
  have h := real_inner_le_norm P T
  rw [hT, mul_one] at h
  linarith

theorem rayLength_pos {P T : E} {C : ℝ} (hT : ‖T‖ = 1) (hC : ‖P‖ < C) :
    0 < rayLength P T C := by
  apply div_pos _ (rayLength_den_pos hT hC)
  nlinarith [norm_nonneg P]

theorem rayLength_lt {P T : E} {C : ℝ} (hT : ‖T‖ = 1) (hC : ‖P‖ < C) :
    rayLength P T C < C := by
  have hd := rayLength_den_pos hT hC
  have h := real_inner_le_norm P T
  rw [hT, mul_one] at h
  unfold rayLength
  rw [div_lt_iff₀ hd]
  have hC₀ : 0 < C := (norm_nonneg P).trans_lt hC
  nlinarith [sq_pos_of_pos (sub_pos.mpr hC),
    mul_nonneg hC₀.le (sub_nonneg.mpr h)]

theorem reflector_norm {P T : E} {C : ℝ} (hT : ‖T‖ = 1) (hC : ‖P‖ < C) :
    ‖P - rayLength P T C • T‖ = C - rayLength P T C := by
  let a := rayLength P T C
  have ha : 0 < a := rayLength_pos hT hC
  have hlt : a < C := rayLength_lt hT hC
  have hden := rayLength_den_pos hT hC
  have heq : a * (2 * (C - ⟪P,T⟫)) = C^2 - ‖P‖^2 := by
    exact div_mul_cancel₀ _ hden.ne'
  change ‖P - a • T‖ = C - a
  apply (sq_eq_sq₀ (norm_nonneg _) (sub_nonneg.mpr hlt.le)).mp
  rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs,
    abs_of_pos ha, hT, mul_one]
  nlinarith only [heq]

theorem reflector_ne_zero {P T : E} {C : ℝ} (hT : ‖T‖ = 1) (hC : ‖P‖ < C) :
    P - rayLength P T C • T ≠ 0 := by
  intro h
  have hn := reflector_norm hT hC
  rw [h, norm_zero] at hn
  linarith [rayLength_lt hT hC]

theorem incoming_ne_tangent {P T : E} {C : ℝ} (hT : ‖T‖ = 1) (hC : ‖P‖ < C) :
    ‖P - rayLength P T C • T‖⁻¹ • (P - rayLength P T C • T) ≠ T := by
  let a := rayLength P T C
  let m := P - a • T
  have hn : ‖m‖ = C-a := reflector_norm hT hC
  have hm : ‖m‖ ≠ 0 := norm_ne_zero_iff.mpr (reflector_ne_zero hT hC)
  intro h
  change ‖m‖⁻¹ • m = T at h
  have h' := congrArg (fun z : E => ‖m‖ • z) h
  rw [smul_smul, mul_inv_cancel₀ hm, one_smul, hn] at h'
  have hp : P = C • T := by
    change P - a • T = (C-a) • T at h'
    rw [sub_smul, sub_left_inj] at h'
    exact h'
  have hCpos : 0 < C := (norm_nonneg P).trans_lt hC
  rw [hp, norm_smul, hT, mul_one, Real.norm_eq_abs,
    abs_of_pos hCpos] at hC
  exact (lt_irrefl _) hC

theorem contDiffOn_rayLength {P T : ℝ → E} {C : ℝ → ℝ} {S : Set ℝ}
    (hP : ContDiffOn ℝ ∞ P S) (hT : ContDiffOn ℝ ∞ T S) (hC : ContDiffOn ℝ ∞ C S)
    (hunit : ∀ t ∈ S, ‖T t‖ = 1) (hlarge : ∀ t ∈ S, ‖P t‖ < C t) :
    ContDiffOn ℝ ∞ (fun t => rayLength (P t) (T t) (C t)) S := by
  unfold rayLength
  have hn : ContDiffOn ℝ ∞ (fun t => ‖P t‖^2) S := hP.norm_sq ℝ
  have hnum : ContDiffOn ℝ ∞ (fun t => C t ^ 2 - ‖P t‖ ^ 2) S := (hC.pow 2).sub hn
  have hden : ContDiffOn ℝ ∞ (fun t => 2 * (C t - ⟪P t,T t⟫)) S :=
    contDiffOn_const.mul (hC.sub (hP.inner ℝ hT))
  exact hnum.div hden (fun t ht => (rayLength_den_pos (hunit t ht) (hlarge t ht)).ne')

theorem unit_tangent_deriv_orthogonal {T : ℝ → E} {t : ℝ} {w : E}
    (hd : HasDerivAt T w t) (hunit : ∀ s, ‖T s‖ = 1) : ⟪T t, w⟫ = 0 := by
  have hn := hd.norm_sq
  have hconst : (fun s => ‖T s‖ ^ 2) = fun _ => (1 : ℝ) := by
    funext s
    simp [hunit]
  rw [hconst] at hn
  have hh := hn.unique (hasDerivAt_const t (1 : ℝ))
  linarith

theorem optical_derivative {P T : ℝ → E} {a C : ℝ → ℝ} {t speed a' : ℝ} {T' : E}
    (hp : HasDerivAt P (speed • T t) t) (ht : HasDerivAt T T' t)
    (ha : HasDerivAt a a' t) (hc : HasDerivAt C speed t)
    (hunit : ∀ s, ‖T s‖ = 1)
    (hlength : ∀ᶠ s in nhds t, ‖P s - a s • T s‖ = C s - a s)
    (hnorm : ‖P t - a t • T t‖ ≠ 0) :
    let m := P t - a t • T t
    let m' := speed • T t - (a t • T' + a' • T t)
    ⟪m', ‖m‖⁻¹ • m - T t⟫ = 0 := by
  let f := fun s => P s - a s • T s
  let w := speed • T t - (a t • T' + a' • T t)
  have hf : HasDerivAt f w t := hp.sub (ha.smul ht)
  have he : (fun s => (C s - a s) ^ 2) =ᶠ[nhds t] (fun s => ‖f s‖ ^ 2) :=
    hlength.mono (fun _ hs => congrArg (fun r : ℝ => r ^ 2) hs.symm)
  have hsq := hf.norm_sq.congr_of_eventuallyEq he
  have hd := hsq.unique ((hc.sub ha).pow 2)
  have hlength_t : ‖f t‖ = C t - a t := by
    have heq : (fun s => ‖f s‖) =ᶠ[nhds t] (fun s => C s - a s) := hlength
    exact heq.eq_of_nhds
  have hinner : ⟪f t, w⟫ = ‖f t‖ * (speed - a') := by
    simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one] at hd
    change 2 * ⟪f t, w⟫ = 2 * (C t - a t) * (speed - a') at hd
    rw [hlength_t]
    linarith
  have horth := unit_tangent_deriv_orthogonal ht hunit
  have hw : ⟪w, T t⟫ = speed - a' := by
    simp [w, inner_sub_left, inner_add_left, real_inner_smul_left, real_inner_comm (T t) T',
      horth, hunit]
  change ⟪w, ‖f t‖⁻¹ • f t - T t⟫ = 0
  rw [inner_sub_right, real_inner_smul_right, real_inner_comm (f t) w, hinner, hw,
    ← mul_assoc, inv_mul_cancel₀ hnorm, one_mul, sub_self]

theorem reflect_eq_tangent [Fact (Module.finrank ℝ E = 2)] {u T w : E}
    (hu : ‖u‖ = 1) (hT : ‖T‖ = 1) (hw : w ≠ 0) (hne : u ≠ T)
    (horth : ⟪w, u - T⟫ = 0) :
    (2 * ⟪u,w⟫ / ‖w‖^2) • w - u = T := by
  have hn : u - T ≠ 0 := sub_ne_zero.mpr hne
  have hsum : ⟪u - T, u + T⟫ = 0 := by
    simp only [inner_sub_left, inner_add_right, real_inner_self_eq_norm_sq, hu, hT, one_pow]
    rw [real_inner_comm T u]
    ring
  have hw' : ⟪u-T,w⟫ = 0 := (real_inner_comm _ _).trans horth
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp
    (Submodule.mem_span_singleton_of_inner_eq_zero_of_inner_eq_zero hn hw hsum hw')
  have hdot : ⟪T,w⟫ = ⟪u,w⟫ := by
    rw [inner_sub_left] at hw'
    linarith
  have hcoef := congrArg (fun z : E => ⟪z,w⟫) hc
  change ⟪c • w,w⟫ = ⟪u+T,w⟫ at hcoef
  rw [real_inner_smul_left, real_inner_self_eq_norm_sq, inner_add_left, hdot,
    ← two_mul] at hcoef
  have hc' : 2 * ⟪u,w⟫ / ‖w‖^2 = c :=
    (div_eq_iff (pow_ne_zero _ (norm_ne_zero_iff.mpr hw))).mpr hcoef.symm
  rw [hc', hc, add_sub_cancel_left]

theorem reflector_singular_iff {u T T' : E} {a s : ℝ}
    (hu : ‖u‖ = 1) (hT : ‖T‖ = 1) (hne : u ≠ T) (ha : a ≠ 0)
    (ht : ⟪T,T'⟫ = 0) (ho : ⟪s • T - a • T', u - T⟫ = 0) :
    s • T - a • T' = 0 ↔ T' = 0 := by
  constructor
  · intro hm
    have hh := congrArg (fun z : E => ⟪z,T'⟫) hm
    simp [inner_sub_left, real_inner_smul_left, ht] at hh
    exact hh.resolve_left ha
  · intro hz
    subst T'
    have hpos : 0 < ‖u-T‖ ^ 2 := pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne)) _
    rw [norm_sub_sq_real, hu, hT] at hpos
    have hneg : ⟪u,T⟫ - 1 ≠ 0 := by
      intro hzero
      nlinarith
    have hs : s * (⟪u,T⟫ - 1) = 0 := by
      rw [mul_sub, mul_one]
      simpa [inner_sub_right, real_inner_smul_left, real_inner_comm u T, hT] using ho
    have hz' : s = 0 := (mul_eq_zero.mp hs).resolve_right hneg
    simp [hz']

end MO464148

namespace MO464148

open Set Filter OMA.S_mo_464148
open scoped Topology RealInnerProductSpace

private theorem closure_interval_without_finite {a b : ℝ} (hab : a < b)
    {F : Set ℝ} (hF : F.Finite) : closure (Ioo a b \ F) = Icc a b := by
  apply Subset.antisymm
  · exact closure_minimal ((sdiff_subset).trans Ioo_subset_Icc_self) isClosed_Icc
  · rw [← closure_Ioo hab.ne]
    have h := (hF.countable.dense_compl ℝ).open_subset_closure_inter
      (t := Ioo a b) isOpen_Ioo
    exact closure_minimal h isClosed_closure

private theorem characteristic_parameter_unique {m' T w : Plane} {a z beta gamma : ℝ}
    (ht : ⟪T,w⟫ = 0) (hw : w ≠ 0)
    (ha : m' + a • w = beta • T) (hz : m' + z • w = gamma • T) :
    z = a := by
  have he : (z-a) • w = (gamma-beta) • T := by
    calc
      (z-a) • w = (m' + z • w) - (m' + a • w) := by rw [sub_smul]; abel
      _ = (gamma-beta) • T := by rw [hz, ha, sub_smul]
  have hi := congrArg (fun p : Plane => ⟪p,w⟫) he
  have hnorm : ‖w‖ ^ 2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.mpr hw)
  have heq : (z-a) * ‖w‖^2 = 0 := by
    simpa only [real_inner_smul_left, real_inner_self_eq_norm_sq, ht, mul_zero] using hi
  exact sub_eq_zero.mp ((mul_eq_zero.mp heq).resolve_right hnorm)

theorem catacaustic_eq_image {m P T : ℝ → Plane} {a b : ℝ} (hab : a < b)
    {alpha : ℝ → ℝ} {A : Set ℝ} (hA : ∀ t, 0 ≤ alpha t → alpha t ∈ A)
    (hP : Continuous P)
    (hfinite : {t ∈ Ioo a b | deriv m t = 0}.Finite)
    (hregular : ∀ t ∈ Ioo a b, deriv m t ≠ 0 →
      m t ≠ 0 ∧ reflDir m 0 t = T t ∧
        HasDerivAt (reflDir m 0) (deriv T t) t ∧ deriv T t ≠ 0 ∧
        ⟪T t, deriv T t⟫ = 0 ∧ 0 ≤ alpha t ∧
        P t = m t + alpha t • T t ∧
        ∃ beta : ℝ, deriv m t + alpha t • deriv T t = beta • T t) :
    catacaustic m 0 a b A = P '' Icc a b := by
  let F := {t ∈ Ioo a b | deriv m t = 0}
  let U := Ioo a b \ F
  have hU : ∀ t, t ∈ U ↔ t ∈ Ioo a b ∧ deriv m t ≠ 0 := by
    intro t
    constructor
    · rintro ⟨ht, hn⟩
      exact ⟨ht, fun h => hn ⟨ht,h⟩⟩
    · rintro ⟨ht, hn⟩
      exact ⟨ht, fun h => hn h.2⟩
  have hset : {p | ∃ t ∈ Ioo a b, deriv m t ≠ 0 ∧ m t ≠ 0 ∧
      ∃ z ∈ A, IsCharPoint m 0 t z p} = P '' U := by
    ext p
    constructor
    · rintro ⟨t, ht, hmt, _, z, _, hp, r', hr', gamma, hg⟩
      obtain ⟨_, hr, hd, hn, ho, _, he, beta, hbeta⟩ := hregular t ht hmt
      have hw : r' = deriv T t := hr'.unique hd
      rw [hw, hr] at hg
      have hz := characteristic_parameter_unique ho hn hbeta hg
      rw [hz, hr, ← he] at hp
      exact ⟨t, (hU t).mpr ⟨ht,hmt⟩, hp.symm⟩
    · rintro ⟨t, ht, rfl⟩
      obtain ⟨ht,hmt⟩ := (hU t).mp ht
      obtain ⟨hm, hr, hd, _, _, hpos, he, beta, hbeta⟩ := hregular t ht hmt
      exact ⟨t, ht, hmt, hm, alpha t, hA t hpos, by simpa only [hr] using he,
        deriv T t, hd, beta, by simpa only [hr] using hbeta⟩
  unfold catacaustic
  rw [hset]
  have hcl : closure U = Icc a b := closure_interval_without_finite hab hfinite
  apply Subset.antisymm
  · apply closure_minimal (image_mono _)
    · exact (isCompact_Icc.image hP).isClosed
    · rw [← hcl]
      exact subset_closure
  · rw [← hcl]
    exact image_closure_subset_closure_image hP

end MO464148

namespace MO464148

open Set OMA.S_mo_464148
open scoped ContDiff

private noncomputable def toPlane : (ℝ × ℝ) →L[ℝ] Plane :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (EuclideanSpace.single 0 1) +
  (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (EuclideanSpace.single 1 1)

@[simp] private theorem toPlane_zero (p : ℝ × ℝ) : toPlane p 0 = p.1 := by
  simp [toPlane]

@[simp] private theorem toPlane_one (p : ℝ × ℝ) : toPlane p 1 = p.2 := by
  simp [toPlane]

noncomputable def heartPath (R t : ℝ) : Plane :=
  toPlane (horizontal R t ^ 3, ordinate R t)

noncomputable def heartDirection (R t : ℝ) : Plane :=
  toPlane (signedTangentX R t, signedTangentY R t)

noncomputable def signedSpeed (R t : ℝ) : ℝ := Real.sin t * tangentLength R t

theorem heartPath_image {R : ℝ} (hR : 1 < R) (hD : discriminant R = 0) :
    heartPath R '' Icc (-Real.pi) Real.pi = heartCurve := by
  ext p
  constructor
  · rintro ⟨t, _, rfl⟩
    simpa [heartCurve, heartPath] using parametrized_heart hR hD t
  · intro hp
    obtain ⟨t, ht, hx, hy⟩ := heart_covered hR hD hp
    refine ⟨t, ht, ?_⟩
    apply PiLp.ext
    intro i
    fin_cases i
    · simpa [heartPath] using hx
    · simpa [heartPath] using hy

theorem heartDirection_unit {R : ℝ} (hR : 1 < R) (t : ℝ) : ‖heartDirection R t‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  simpa [heartDirection] using signedTangent_unit hR t

theorem contDiff_heartPath {R : ℝ} (hR : 1 < R) : ContDiff ℝ ∞ (heartPath R) :=
  toPlane.contDiff.comp (contDiff_heart hR)

theorem contDiff_heartDirection {R : ℝ} (hR : 1 < R) : ContDiff ℝ ∞ (heartDirection R) :=
  toPlane.contDiff.comp (contDiff_iff_contDiffAt.mpr fun t =>
    ((analytic_signedTangent hR t).1.prod (analytic_signedTangent hR t).2).contDiffAt)

theorem hasDerivAt_heartPath {R : ℝ} (hR : 1 < R) (t : ℝ) :
    HasDerivAt (heartPath R) (signedSpeed R t • heartDirection R t) t := by
  have hd := toPlane.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_heart hR t)
  have he : signedSpeed R t • heartDirection R t =
      toPlane (Real.sin t * tangentX R t, Real.sin t * tangentY R t) := by
    apply PiLp.ext
    intro i
    have hn := (tangentLength_pos hR t).ne'
    fin_cases i
    · simp [signedSpeed, heartDirection, signedTangentX]
      field_simp
    · simp [signedSpeed, heartDirection, signedTangentY]
      field_simp
  rw [he]
  exact hd

theorem finite_heartDirection_deriv_zero {R : ℝ} (hR : 1 < R) (a b : ℝ) :
    {t ∈ Icc a b | deriv (heartDirection R) t = 0}.Finite := by
  apply (finite_tangentX_deriv_zero hR a b).subset
  rintro t ⟨ht, hz⟩
  refine ⟨ht, ?_⟩
  have hd := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.comp_hasDerivAt t
    ((contDiff_heartDirection hR).differentiable (by simp) t).hasDerivAt
  have he : (fun t => EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) (heartDirection R t)) =
      signedTangentX R := by
    funext t
    change heartDirection R t 0 = _
    simp [heartDirection]
  rw [hz, map_zero] at hd
  exact he ▸ hd.deriv

theorem contDiff_signedSpeed {R : ℝ} (hR : 1 < R) : ContDiff ℝ ∞ (signedSpeed R) := by
  have hx : ContDiff ℝ ∞ (tangentX R) := by unfold tangentX; fun_prop
  have hy : ContDiff ℝ ∞ (tangentY R) :=
    contDiff_snd.comp (contDiff_tangent hR)
  have hlen : ContDiff ℝ ∞ (tangentLength R) :=
    ((hx.pow 2).add (hy.pow 2)).sqrt (fun t =>
      (Real.sqrt_pos.mp (tangentLength_pos hR t)).ne')
  exact Real.contDiff_sin.mul hlen

theorem exists_opticalLength {R : ℝ} (hR : 1 < R) :
    ∃ C : ℝ → ℝ, ContDiff ℝ ∞ C ∧
      (∀ t, HasDerivAt C (signedSpeed R t) t) ∧
      ∀ t ∈ Icc (-Real.pi) Real.pi, ‖heartPath R t‖ < C t := by
  let V := signedSpeed R
  let F : ℝ → ℝ := fun t => ∫ s in (0 : ℝ)..t, V s
  have hv : ContDiff ℝ ∞ V := contDiff_signedSpeed hR
  have hd (t : ℝ) : HasDerivAt F (V t) t :=
    intervalIntegral.integral_hasDerivAt_right (hv.continuous.intervalIntegrable _ _)
      hv.continuous.aestronglyMeasurable.stronglyMeasurableAtFilter hv.continuous.continuousAt
  have hF : ContDiff ℝ ∞ F := by
    apply contDiff_infty_iff_deriv.mpr
    refine ⟨fun t => (hd t).differentiableAt, ?_⟩
    have he : deriv F = V := funext fun t => (hd t).deriv
    rwa [he]
  have hcont : Continuous (fun t => ‖heartPath R t‖ - F t) :=
    (contDiff_heartPath hR).continuous.norm.sub hF.continuous
  obtain ⟨x, _, hx⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr (by linarith [Real.pi_pos] : -Real.pi ≤ Real.pi)) hcont.continuousOn
  let k := ‖heartPath R x‖ - F x + 1
  refine ⟨fun t => F t + k, hF.add contDiff_const, fun t => (hd t).add_const k, ?_⟩
  intro t ht
  have hh := hx ht
  change ‖heartPath R t‖ - F t ≤ ‖heartPath R x‖ - F x at hh
  dsimp [k]
  linarith

end MO464148

namespace MO464148

open Set Filter OMA.S_mo_464148
open scoped ContDiff Topology RealInnerProductSpace EuclideanSpace

theorem heart_mirror : type_of% @OMA.S_mo_464148.main := by
  obtain ⟨R, hR, hD⟩ := exists_radius_sq
  obtain ⟨C, hC, hC', hlarge⟩ := exists_opticalLength hR.1
  let P := heartPath R
  let T := heartDirection R
  let a := -Real.pi
  let b := Real.pi
  have hab : a < b := by dsimp [a,b]; linarith [Real.pi_pos]
  let alpha := fun t => rayLength (P t) (T t) (C t)
  let m := fun t => P t - alpha t • T t
  have hp := contDiff_heartPath hR.1
  have ht := contDiff_heartDirection hR.1
  have hunit := heartDirection_unit hR.1
  have hα : ContDiffOn ℝ ∞ alpha (Icc a b) :=
    contDiffOn_rayLength hp.contDiffOn ht.contDiffOn hC.contDiffOn
      (fun t _ => hunit t) hlarge
  have hms : ContDiffOn ℝ ∞ m (Icc a b) :=
    hp.contDiffOn.sub (hα.smul ht.contDiffOn)
  have han (t : ℝ) (h : t ∈ Ioo a b) : ContDiffAt ℝ ∞ alpha t :=
    hα.contDiffAt (mem_of_superset (isOpen_Ioo.mem_nhds h) Ioo_subset_Icc_self)
  have hmn (t : ℝ) (h : t ∈ Ioo a b) : ContDiffAt ℝ ∞ m t :=
    hms.contDiffAt (mem_of_superset (isOpen_Ioo.mem_nhds h) Ioo_subset_Icc_self)
  have hdT (t : ℝ) : HasDerivAt T (deriv T t) t :=
    (ht.differentiable (by simp) t).hasDerivAt
  have hdM (t : ℝ) (h : t ∈ Ioo a b) :
      deriv m t = (signedSpeed R t - deriv alpha t) • T t - alpha t • deriv T t := by
    have hda := ((han t h).differentiableAt (by simp)).hasDerivAt
    have hm := ((hasDerivAt_heartPath hR.1 t).sub (hda.smul (hdT t))).deriv
    change deriv m t = _ at hm
    rw [hm, sub_smul]
    abel
  have hzero (t : ℝ) (h : t ∈ Ioo a b) : m t ≠ 0 :=
    reflector_ne_zero (hunit t) (hlarge t (Ioo_subset_Icc_self h))
  have horth (t : ℝ) (h : t ∈ Ioo a b) :
      ⟪deriv m t, ‖m t‖⁻¹ • m t - T t⟫ = 0 := by
    have ha := ((han t h).differentiableAt (by simp)).hasDerivAt
    have hlen : ∀ᶠ s in 𝓝 t, ‖P s - alpha s • T s‖ = C s - alpha s := by
      filter_upwards [isOpen_Ioo.mem_nhds h] with z hz
      exact reflector_norm (hunit z) (hlarge z (Ioo_subset_Icc_self hz))
    have hh := optical_derivative (hasDerivAt_heartPath hR.1 t) (hdT t)
      ha (hC' t) hunit hlen (norm_ne_zero_iff.mpr (hzero t h))
    have hw : deriv m t =
        signedSpeed R t • T t - (alpha t • deriv T t + deriv alpha t • T t) := by
      rw [hdM t h, sub_smul]
      abel
    rw [hw]
    exact hh
  have hu (t : ℝ) (h : t ∈ Ioo a b) : ‖‖m t‖⁻¹ • m t‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hzero t h))]
  have hne (t : ℝ) (h : t ∈ Ioo a b) : ‖m t‖⁻¹ • m t ≠ T t :=
    incoming_ne_tangent (hunit t) (hlarge t (Ioo_subset_Icc_self h))
  have htorth (t : ℝ) : ⟪T t, deriv T t⟫ = 0 :=
    unit_tangent_deriv_orthogonal (hdT t) hunit
  have hsing (t : ℝ) (h : t ∈ Ioo a b) : deriv m t = 0 ↔ deriv T t = 0 := by
    have ho := horth t h
    rw [hdM t h] at ho ⊢
    exact reflector_singular_iff (hu t h) (hunit t) (hne t h)
      (rayLength_pos (hunit t) (hlarge t (Ioo_subset_Icc_self h))).ne' (htorth t) ho
  have hf : {t ∈ Ioo a b | deriv m t = 0}.Finite := by
    apply (finite_heartDirection_deriv_zero hR.1 a b).subset
    rintro t ⟨ht', hz⟩
    exact ⟨Ioo_subset_Icc_self ht', (hsing t ht').mp hz⟩
  have hreflect (t : ℝ) (h : t ∈ Ioo a b) (hreg : deriv m t ≠ 0) :
      reflDir m 0 t = T t := by
    simpa only [reflDir, sub_zero] using
      reflect_eq_tangent (hu t h) (hunit t) hreg (hne t h) (horth t h)
  have hregular (t : ℝ) (h : t ∈ Ioo a b) (hreg : deriv m t ≠ 0) :
      m t ≠ 0 ∧ reflDir m 0 t = T t ∧
        HasDerivAt (reflDir m 0) (deriv T t) t ∧ deriv T t ≠ 0 ∧
        ⟪T t, deriv T t⟫ = 0 ∧ 0 ≤ alpha t ∧
        P t = m t + alpha t • T t ∧
        ∃ beta : ℝ, deriv m t + alpha t • deriv T t = beta • T t := by
    have hmc : ContinuousAt (deriv m) t :=
      ((hmn t h).derivWithin (m := 0) (by simp)).continuousAt
    have hseq : reflDir m 0 =ᶠ[𝓝 t] T := by
      filter_upwards [isOpen_Ioo.mem_nhds h, hmc.eventually_ne hreg] with z hz hzr
      exact hreflect z hz hzr
    refine ⟨hzero t h, hreflect t h hreg, (hdT t).congr_of_eventuallyEq hseq,
      fun hz => hreg ((hsing t h).mpr hz), htorth t,
      (rayLength_pos (hunit t) (hlarge t (Ioo_subset_Icc_self h))).le, ?_, ?_⟩
    · change P t = P t - alpha t • T t + alpha t • T t
      abel
    · refine ⟨signedSpeed R t - deriv alpha t, ?_⟩
      rw [hdM t h]
      abel
  refine ⟨m, a, b, 0, ⟨hab, hms, hf⟩, ?_, ?_⟩
  · rw [catacaustic_eq_image (alpha := alpha) (A := Ici 0) hab (fun _ hz => hz) hp.continuous hf hregular]
    exact heartPath_image hR.1 hD
  · rw [catacaustic_eq_image (alpha := alpha) (A := univ) hab (fun _ _ => mem_univ _) hp.continuous hf hregular]
    exact heartPath_image hR.1 hD

end MO464148

theorem OMA.solution : type_of% @OMA.S_mo_464148.main := by
  exact MO464148.heart_mirror
