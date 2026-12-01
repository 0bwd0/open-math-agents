import OMAStatements.S_mo_84465
import Mathlib
open Set Filter MeasureTheory Topology OMA.S_mo_84465
private def U : Set ℂ := {z | 0 < z.re}
private noncomputable def E (z : ℂ) := z ^ ((2:ℂ)⁻¹)
private lemma evalE {h : ℝ} (hh : 0 < h) : E h = (Real.sqrt h : ℂ) := by
  rw [E, Real.sqrt_eq_rpow, Complex.ofReal_cpow hh.le]
  simp
private lemma eigen {h : ℝ} (hh : 0 < h) : Eigen (fun x => x^2) h (E h) := by
  let s := Real.sqrt h
  have hs : 0 < s := Real.sqrt_pos.2 hh
  have hsq : s^2 = h := Real.sq_sqrt hh.le
  let b := (2*s)⁻¹
  have hb : 0 < b := by dsimp [b]; positivity
  let u := fun x : ℝ => Real.exp (-b*x^2)
  have du (x : ℝ) : HasDerivAt u ((-b*(2*x))*u x) x := by
    convert (((hasDerivAt_const x (-b)).mul ((hasDerivAt_id x).pow 2)).exp) using 1 <;> simp [u] <;> ring
  have d : deriv u = fun x => (-b*(2*x))*u x := funext fun x => (du x).deriv
  refine ⟨u, by dsimp [u]; fun_prop, ?_, ⟨0, by simp [u]⟩, ?_⟩
  · apply (memLp_two_iff_integrable_sq (by dsimp [u]; fun_prop)).2
    convert integrable_exp_neg_mul_sq (show 0 < 2*b by positivity) using 2 with x
    dsimp [u]; rw [sq, ← Real.exp_add]; congr 1; ring
  · intro x
    have dd := (((hasDerivAt_const x (-b)).mul ((hasDerivAt_const x (2:ℝ)).mul (hasDerivAt_id x))).mul (du x)).deriv
    change deriv (fun y => -b*(2*y)*u y) x = (0*(2*x) + -b*(0*x+2*1))*u x + (-b*(2*x))*(-b*(2*x)*u x) at dd
    rw [d, dd, evalE hh, ← Complex.ofReal_mul]
    apply congrArg Complex.ofReal
    change -h * (_ * u x + _ * _) + x^2 * u x = s * u x
    simp only [zero_mul, add_zero, mul_one, zero_add]
    rw [← hsq]
    dsimp only [b]
    field_simp [ne_of_gt hs]
    <;> ring

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_84465.main) := by
  intro H
  have hU : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hconv : Convex ℝ U := convex_halfSpace_re_gt 0
  have hpos (h : ℝ) (hh : 0 < h) : (h:ℂ) ∈ U := hh
  have hf : (0:ℂ) ∈ frontier U := by
    rw [frontier, hU.interior_eq]
    refine ⟨Metric.mem_closure_iff.mpr ?_, by simp [U]⟩
    intro ε hε
    refine ⟨((ε/2:ℝ):ℂ), hpos _ (by positivity), ?_⟩
    simpa [Complex.dist_eq, abs_of_pos hε] using half_lt_self hε
  have hc : Tendsto (fun x : ℝ => x^2) (cocompact ℝ) atTop := by
    simpa [Function.comp_def, Real.norm_eq_abs, sq_abs] using (tendsto_pow_atTop (α := ℝ) (by decide : 2 ≠ 0)).comp (tendsto_norm_cocompact_atTop (E := ℝ))
  obtain ⟨a, ha⟩ := H (fun x => x^2) (by fun_prop) hc U hU hconv.isPreconnected hpos hf E (fun x hx => (differentiableAt_id.cpow_const (Or.inl hx)).differentiableWithinAt) (fun _ => eigen)
  obtain ⟨C, δ, hδ, hc⟩ := ha 0
  simp only [zero_add, Finset.range_one, Finset.sum_singleton, pow_zero, mul_one, pow_one] at hc
  let t := min (min δ 1) ((4*(|C|+1))⁻¹)
  have ht : 0 < t := by dsimp [t]; positivity
  have htδ : t ≤ δ := le_trans (min_le_left ..) (min_le_left ..)
  have ht1 : t ≤ 1 := le_trans (min_le_left ..) (min_le_right ..)
  have htC : t*(4*(|C|+1)) ≤ 1 := by
    apply (le_div_iff₀ (by positivity)).mp
    rw [one_div]
    exact min_le_right ..
  let x := t/2
  have hx : 0 < x := by dsimp [x]; positivity
  have hxx : x^2 < δ := by dsimp [x]; nlinarith [mul_nonneg ht.le (sub_nonneg.mpr ht1)]
  have h1 := hc (x^2) (by positivity) hxx
  have h2 := hc ((x/2)^2) (by positivity) (by nlinarith [sq_pos_of_pos hx])
  rw [evalE (by positivity), Real.sqrt_sq hx.le] at h1
  rw [evalE (by positivity), Real.sqrt_sq (by positivity)] at h2
  have key := dist_triangle ((x:ℝ):ℂ) (a 0) ((x/2:ℝ):ℂ)
  rw [dist_comm (a 0)] at key
  simp only [dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ x-x/2 by linarith)] at key
  have h3 : C*x ≤ 1/8 := by dsimp [x]; nlinarith [mul_le_mul_of_nonneg_left (le_abs_self C) ht.le]
  nlinarith [mul_le_mul_of_nonneg_right h3 hx.le]
