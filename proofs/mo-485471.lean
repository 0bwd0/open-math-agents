import OMAStatements.S_mo_485471
import Mathlib

open scoped ContDiff
open OMA.S_mo_485471

namespace OMA.P_mo_485471

/-- The hyperbolic plane in the chart given by projecting the hyperboloid: `g_ij = δ_ij - x_i x_j / (1 + |x|^2)`. -/
noncomputable def G (x : Fin 2 → ℝ) (i j : Fin 2) : ℝ :=
  (if i = j then 1 else 0) - x i * x j / (1 + x 0 * x 0 + x 1 * x 1)

/-- The denominator is nonzero. -/
lemma D_ne (x : Fin 2 → ℝ) : (1 + x 0 * x 0 + x 1 * x 1) ≠ 0 := by
  have h0 := mul_self_nonneg (x 0)
  have h1 := mul_self_nonneg (x 1)
  intro h
  linarith

/-- The denominator is positive. -/
lemma D_pos (x : Fin 2 → ℝ) : 0 < (1 + x 0 * x 0 + x 1 * x 1) := by
  have h0 := mul_self_nonneg (x 0)
  have h1 := mul_self_nonneg (x 1)
  linarith

/-- Entry 00. -/
lemma G00 (x : Fin 2 → ℝ) : G x 0 0 = 1 - x 0 * x 0 / (1 + x 0 * x 0 + x 1 * x 1) := by simp [G]
/-- Entry 01. -/
lemma G01 (x : Fin 2 → ℝ) : G x 0 1 = 0 - x 0 * x 1 / (1 + x 0 * x 0 + x 1 * x 1) := by simp [G]
/-- Entry 10. -/
lemma G10 (x : Fin 2 → ℝ) : G x 1 0 = 0 - x 1 * x 0 / (1 + x 0 * x 0 + x 1 * x 1) := by simp [G]
/-- Entry 11. -/
lemma G11 (x : Fin 2 → ℝ) : G x 1 1 = 1 - x 1 * x 1 / (1 + x 0 * x 0 + x 1 * x 1) := by simp [G]

/-- The metric coefficients are smooth. -/
lemma G_smooth (c : ℝ) (i j : Fin 2) :
    ContDiff ℝ ∞ (fun x : Fin 2 → ℝ => c - x i * x j / (1 + x 0 * x 0 + x 1 * x 1)) :=
  contDiff_const.sub
    (((contDiff_apply ℝ ℝ i).mul (contDiff_apply ℝ ℝ j)).div
      ((contDiff_const.add ((contDiff_apply ℝ ℝ 0).mul (contDiff_apply ℝ ℝ 0))).add
        ((contDiff_apply ℝ ℝ 1).mul (contDiff_apply ℝ ℝ 1))) D_ne)

/-- The coordinate vector. -/
noncomputable def e (k : Fin 2) : Fin 2 → ℝ := Pi.single k 1

/-- The hyperbolic metric as a metric tensor. -/
noncomputable def hyp : MetricTensor 2 where
  tensor := fun x => Matrix.of (G x)
  smooth := by
    intro i j
    exact G_smooth _ i j
  posDef := by
    intro x
    have hD := D_pos x
    have hD' := D_ne x
    refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ ?_
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [G, Matrix.conjTranspose_apply] <;> ring
    · intro v hv
      have hv' : 0 < v 0 * v 0 + v 1 * v 1 := by
        by_contra hcon
        apply hv
        have h0 : v 0 = 0 := by nlinarith [mul_self_nonneg (v 0), mul_self_nonneg (v 1)]
        have h1 : v 1 = 0 := by nlinarith [mul_self_nonneg (v 0), mul_self_nonneg (v 1)]
        funext i
        fin_cases i <;> simp [h0, h1]
      have e : star v ⬝ᵥ (Matrix.of (G x)).mulVec v =
          (v 0 * v 0 + v 1 * v 1 + (x 0 * v 1 - x 1 * v 0) ^ 2) / (1 + x 0 * x 0 + x 1 * x 1) := by
        simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two, G]
        field_simp
        ring
      rw [e]
      have := sq_nonneg (x 0 * v 1 - x 1 * v 0)
      apply div_pos _ hD
      linarith

/-- Derivative of the metric coefficient along a line. -/
lemma line_deriv (c a b u v α β μ ν : ℝ) :
    HasDerivAt (fun t : ℝ => c - (a + t * α) * (b + t * β) /
        (1 + (u + t * μ) * (u + t * μ) + (v + t * ν) * (v + t * ν)))
      (-(((α * b + a * β) * (1 + u * u + v * v) - a * b * (2 * u * μ + 2 * v * ν)) /
        (1 + u * u + v * v) ^ 2)) 0 := by
  have hl : ∀ a α : ℝ, HasDerivAt (fun t : ℝ => a + t * α) α 0 := by
    intro a α
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const α).const_add a
  have hn : HasDerivAt (fun t : ℝ => (a + t * α) * (b + t * β)) (α * b + a * β) 0 :=
    ((hl a α).mul (hl b β)).congr_deriv (by ring)
  have hd : HasDerivAt (fun t : ℝ => 1 + (u + t * μ) * (u + t * μ) + (v + t * ν) * (v + t * ν))
      (2 * u * μ + 2 * v * ν) 0 :=
    ((((hl u μ).mul (hl u μ)).const_add 1).add ((hl v ν).mul (hl v ν))).congr_deriv (by ring)
  have hne : (1 : ℝ) + (u + 0 * μ) * (u + 0 * μ) + (v + 0 * ν) * (v + 0 * ν) ≠ 0 := by
    have h0 := mul_self_nonneg (u + 0 * μ)
    have h1 := mul_self_nonneg (v + 0 * ν)
    intro h
    linarith
  exact ((hn.div hd hne).const_sub c).congr_deriv (by simp only [zero_mul, add_zero])

/-- Derivative of a Christoffel symbol along a line. -/
lemma line_deriv2 (a0 α0 c a b u v α β μ ν : ℝ) :
    HasDerivAt (fun t : ℝ => -(a0 + t * α0) * (c - (a + t * α) * (b + t * β) /
        (1 + (u + t * μ) * (u + t * μ) + (v + t * ν) * (v + t * ν))))
      (-α0 * (c - a * b / (1 + u * u + v * v)) + -a0 *
        (-(((α * b + a * β) * (1 + u * u + v * v) - a * b * (2 * u * μ + 2 * v * ν)) /
        (1 + u * u + v * v) ^ 2))) 0 := by
  have hl0 : HasDerivAt (fun t : ℝ => a0 + t * α0) α0 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const α0).const_add a0
  have hl : HasDerivAt (fun t : ℝ => -(a0 + t * α0)) (-α0) 0 := hl0.neg
  exact (hl.mul (line_deriv c a b u v α β μ ν)).congr_deriv (by simp only [zero_mul, add_zero])

/-- A partial derivative is the derivative along the coordinate line. -/
lemma pd_line (f : (Fin 2 → ℝ) → ℝ) (x : Fin 2 → ℝ) (k : Fin 2) (f' : ℝ)
    (hf : DifferentiableAt ℝ f x)
    (h : HasDerivAt (fun t : ℝ => f (x + t • e k)) f' 0) :
    partialDeriv k f x = f' := by
  have hg : HasDerivAt (fun t : ℝ => x + t • e k)
      (e k) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (e k)).const_add x
  have he0 : x + (0 : ℝ) • e k = x := by simp
  have hf' : HasFDerivAt f (fderiv ℝ f x) (x + (0 : ℝ) • e k) := by
    rw [he0]
    exact hf.hasFDerivAt
  have h2 := hf'.comp_hasDerivAt (0 : ℝ) hg
  exact h2.unique h

/-- The metric coefficients are differentiable. -/
lemma G_diff (c : ℝ) (i j : Fin 2) (x : Fin 2 → ℝ) :
    DifferentiableAt ℝ (fun y : Fin 2 → ℝ => c - y i * y j / (1 + y 0 * y 0 + y 1 * y 1)) x :=
  (G_smooth c i j).differentiable (by simp) x

/-- Partial derivatives of the metric coefficients. -/
lemma pd_G (i j k : Fin 2) (x : Fin 2 → ℝ) :
    partialDeriv k (fun y => G y i j) x =
      (-(((e k i * x j + x i * e k j) * (1 + x 0 * x 0 + x 1 * x 1) -
        x i * x j * (2 * x 0 * e k 0 + 2 * x 1 * e k 1)) /
        (1 + x 0 * x 0 + x 1 * x 1) ^ 2)) :=
  pd_line _ x k _ (G_diff _ i j x)
    (line_deriv _ (x i) (x j) (x 0) (x 1) (e k i) (e k j)
      (e k 0) (e k 1))

/-- Partial derivatives of the Christoffel symbols in closed form. -/
lemma pd_G2 (a i j k : Fin 2) (x : Fin 2 → ℝ) :
    partialDeriv k (fun y => -(y a) * G y i j) x =
      -(e k a) * ((if i = j then 1 else 0) - x i * x j / (1 + x 0 * x 0 + x 1 * x 1)) +
      -(x a) *
      (-(((e k i * x j + x i * e k j) * (1 + x 0 * x 0 + x 1 * x 1) -
        x i * x j * (2 * x 0 * e k 0 + 2 * x 1 * e k 1)) /
        (1 + x 0 * x 0 + x 1 * x 1) ^ 2)) :=
  pd_line _ x k _ ((((contDiff_apply ℝ ℝ a).neg.mul (G_smooth _ i j)).differentiable (by simp)) x)
    (line_deriv2 (x a) (e k a) _ (x i) (x j) (x 0) (x 1) (e k i)
      (e k j) (e k 0) (e k 1))

/-- The inverse of the metric. -/
lemma hyp_inv (x : Fin 2 → ℝ) :
    (hyp.tensor x)⁻¹ = Matrix.of (fun a b : Fin 2 => (if a = b then (1 : ℝ) else 0) + x a * x b) := by
  have hD := D_ne x
  apply Matrix.inv_eq_right_inv
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [hyp, G, Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp <;> ring

/-- The Christoffel symbols of the hyperbolic metric: `Γ^a_ij = - x_a g_ij`. -/
lemma chris (x : Fin 2 → ℝ) (a i j : Fin 2) : christoffel hyp x a i j = -(x a) * G x i j := by
  have hD := D_ne x
  have hp : ∀ k i j : Fin 2, partialDeriv k (fun y => hyp.tensor y i j) x =
      (-(((e k i * x j + x i * e k j) * (1 + x 0 * x 0 + x 1 * x 1) -
        x i * x j * (2 * x 0 * e k 0 + 2 * x 1 * e k 1)) /
        (1 + x 0 * x 0 + x 1 * x 1) ^ 2)) := fun k i j => pd_G i j k x
  unfold christoffel
  rw [hyp_inv]
  simp only [hp, Fin.sum_univ_two, Matrix.of_apply]
  fin_cases a <;> fin_cases i <;> fin_cases j <;>
    simp [G, e, Pi.single_apply] <;> field_simp <;> ring

/-- The curvature tensor of the hyperbolic metric. -/
lemma curv (x : Fin 2 → ℝ) (a i j k : Fin 2) :
    curvature hyp x a i j k =
      -((if a = i then 1 else 0) * G x j k - (if a = j then 1 else 0) * G x i k) := by
  have hD := D_ne x
  unfold curvature
  simp only [chris, pd_G2, Fin.sum_univ_two]
  fin_cases a <;> fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp [G, e, Pi.single_apply] <;> field_simp <;> ring

/-- The hyperbolic metric has nonpositive curvature. -/
lemma sect (x u v : Fin 2 → ℝ) : sectionalNumerator hyp x u v ≤ 0 := by
  have hD := D_ne x
  have hD' := D_pos x
  have key : sectionalNumerator hyp x u v =
      -((u 0 * v 1 - u 1 * v 0) ^ 2 / (1 + x 0 * x 0 + x 1 * x 1)) := by
    have ht : ∀ a b : Fin 2, hyp.tensor x a b = G x a b := fun _ _ => rfl
    simp only [sectionalNumerator, curv, Fin.sum_univ_two, ht]
    simp [G]
    field_simp
    ring
  rw [key]
  exact neg_nonpos.mpr (div_nonneg (sq_nonneg _) hD'.le)

/-- The explicit geodesics, coming from `cosh(st) P + sinh(st)/s W` on the hyperboloid. -/
noncomputable def geo (s : ℝ) (p w : Fin 2 → ℝ) : ℝ → Fin 2 → ℝ :=
  fun t i => Real.cosh (s * t) * p i + Real.sinh (s * t) / s * w i

/-- The squared length of the tangent vector `w` at `p`. -/
noncomputable def Q (p w : Fin 2 → ℝ) : ℝ :=
  w 0 * w 0 + w 1 * w 1 - (p 0 * w 0 + p 1 * w 1) ^ 2 / (1 + p 0 * p 0 + p 1 * p 1)

/-- Velocity of the explicit geodesic. -/
lemma geo_d (s : ℝ) (hs : s ≠ 0) (p w : Fin 2 → ℝ) :
    deriv (geo s p w) =
      fun t i => s ^ 2 * (Real.sinh (s * t) / s) * p i + Real.cosh (s * t) * w i := by
  funext t
  apply HasDerivAt.deriv
  rw [hasDerivAt_pi]
  intro i
  have h1 : HasDerivAt (fun t : ℝ => s * t) s t := by
    simpa using (hasDerivAt_id t).const_mul s
  have hc : HasDerivAt (fun t : ℝ => Real.cosh (s * t)) (Real.sinh (s * t) * s) t :=
    (Real.hasDerivAt_cosh (s * t)).comp t h1
  have hsn : HasDerivAt (fun t : ℝ => Real.sinh (s * t)) (Real.cosh (s * t) * s) t :=
    (Real.hasDerivAt_sinh (s * t)).comp t h1
  exact ((hc.mul_const (p i)).add ((hsn.div_const s).mul_const (w i))).congr_deriv
    (by field_simp)

/-- Acceleration of the explicit geodesic. -/
lemma geo_dd (s : ℝ) (hs : s ≠ 0) (p w : Fin 2 → ℝ) :
    deriv (deriv (geo s p w)) =
      fun t i => s ^ 2 * Real.cosh (s * t) * p i + s ^ 2 * (Real.sinh (s * t) / s) * w i := by
  rw [geo_d s hs]
  funext t
  apply HasDerivAt.deriv
  rw [hasDerivAt_pi]
  intro i
  have h1 : HasDerivAt (fun t : ℝ => s * t) s t := by
    simpa using (hasDerivAt_id t).const_mul s
  have hc : HasDerivAt (fun t : ℝ => Real.cosh (s * t)) (Real.sinh (s * t) * s) t :=
    (Real.hasDerivAt_cosh (s * t)).comp t h1
  have hsn : HasDerivAt (fun t : ℝ => Real.sinh (s * t)) (Real.cosh (s * t) * s) t :=
    (Real.hasDerivAt_sinh (s * t)).comp t h1
  exact ((((hsn.div_const s).const_mul (s ^ 2)).mul_const (p i)).add
    (hc.mul_const (w i))).congr_deriv (by field_simp)

/-- The explicit geodesic has constant speed. -/
lemma speed (c sg s p0 p1 w0 w1 : ℝ) (h1 : c ^ 2 = 1 + sg ^ 2 * s ^ 2)
    (h2 : s ^ 2 = w0 * w0 + w1 * w1 - (p0 * w0 + p1 * w1) ^ 2 / (1 + p0 * p0 + p1 * p1)) :
    (s ^ 2 * sg * p0 + c * w0) * (s ^ 2 * sg * p0 + c * w0) +
      (s ^ 2 * sg * p1 + c * w1) * (s ^ 2 * sg * p1 + c * w1) -
      ((c * p0 + sg * w0) * (s ^ 2 * sg * p0 + c * w0) +
        (c * p1 + sg * w1) * (s ^ 2 * sg * p1 + c * w1)) ^ 2 /
      (1 + (c * p0 + sg * w0) * (c * p0 + sg * w0) + (c * p1 + sg * w1) * (c * p1 + sg * w1)) =
      s ^ 2 := by
  have hDp : (1 + p0 * p0 + p1 * p1) ≠ 0 := by
    have h0 := mul_self_nonneg p0
    have h1 := mul_self_nonneg p1
    intro h
    linarith
  have hD : (1 + (c * p0 + sg * w0) * (c * p0 + sg * w0) + (c * p1 + sg * w1) * (c * p1 + sg * w1)) ≠ 0 := by
    have h0 := mul_self_nonneg (c * p0 + sg * w0)
    have h1 := mul_self_nonneg (c * p1 + sg * w1)
    intro h
    linarith
  have h2' : s ^ 2 * (1 + p0 * p0 + p1 * p1) =
      (w0 * w0 + w1 * w1) * (1 + p0 * p0 + p1 * p1) - (p0 * w0 + p1 * w1) ^ 2 := by
    rw [h2]
    field_simp
  have e : ((s ^ 2 * sg * p0 + c * w0) * (s ^ 2 * sg * p0 + c * w0) +
      (s ^ 2 * sg * p1 + c * w1) * (s ^ 2 * sg * p1 + c * w1) - s ^ 2) *
      (1 + (c * p0 + sg * w0) * (c * p0 + sg * w0) + (c * p1 + sg * w1) * (c * p1 + sg * w1)) =
      ((c * p0 + sg * w0) * (s ^ 2 * sg * p0 + c * w0) +
        (c * p1 + sg * w1) * (s ^ 2 * sg * p1 + c * w1)) ^ 2 := by
    linear_combination (c^2*p0^2*w1^2 - 2*c^2*p0*p1*w0*w1 + c^2*p1^2*w0^2 - p0^2*s^2*sg^2*w1^2
      - p0^2*s^2 + p0^2*w1^2 + 2*p0*p1*s^2*sg^2*w0*w1 - 2*p0*p1*w0*w1 - p1^2*s^2*sg^2*w0^2
      - p1^2*s^2 + p1^2*w0^2 + w0^2 + w1^2) * h1 + (-1) * h2'
  rw [← e, mul_div_cancel_right₀ _ hD]
  ring

/-- The explicit curves are geodesics of the hyperbolic metric. -/
lemma geo_geodesic (s : ℝ) (hs : s ≠ 0) (p w : Fin 2 → ℝ) (h2 : s ^ 2 = Q p w) :
    IsGeodesic hyp (geo s p w) := by
  constructor
  · rw [contDiff_pi]
    intro i
    unfold geo
    fun_prop
  · intro t a
    have h1 : Real.cosh (s * t) ^ 2 = 1 + (Real.sinh (s * t) / s) ^ 2 * s ^ 2 := by
      rw [Real.cosh_sq]
      field_simp
      ring
    have key := speed (Real.cosh (s * t)) (Real.sinh (s * t) / s) s (p 0) (p 1) (w 0) (w 1) h1 h2
    rw [geo_dd s hs, geo_d s hs]
    simp only [chris, Fin.sum_univ_two, G00, G01, G10, G11, geo]
    linear_combination (-(Real.cosh (s * t) * p a + Real.sinh (s * t) / s * w a)) * key

/-- Initial point of the explicit geodesic. -/
lemma geo_zero (s : ℝ) (p w : Fin 2 → ℝ) : geo s p w 0 = p := by
  funext i
  simp [geo]

/-- Initial velocity of the explicit geodesic. -/
lemma geo_d_zero (s : ℝ) (hs : s ≠ 0) (p w : Fin 2 → ℝ) : deriv (geo s p w) 0 = w := by
  rw [geo_d s hs]
  funext i
  simp

/-- The squared length of a nonzero vector is positive. -/
lemma Q_pos (p w : Fin 2 → ℝ) (hw : w ≠ 0) : 0 < Q p w := by
  have hD := D_pos p
  have hD' := D_ne p
  have hw' : 0 < w 0 * w 0 + w 1 * w 1 := by
    by_contra hcon
    apply hw
    have h0 : w 0 = 0 := by nlinarith [mul_self_nonneg (w 0), mul_self_nonneg (w 1)]
    have h1 : w 1 = 0 := by nlinarith [mul_self_nonneg (w 0), mul_self_nonneg (w 1)]
    funext i
    fin_cases i <;> simp [h0, h1]
  have e : Q p w = (w 0 * w 0 + w 1 * w 1 + (p 0 * w 1 - p 1 * w 0) ^ 2) /
      (1 + p 0 * p 0 + p 1 * p 1) := by
    unfold Q
    field_simp
    ring
  rw [e]
  have := sq_nonneg (p 0 * w 1 - p 1 * w 0)
  apply div_pos _ hD
  linarith

/-- The hyperbolic plane is a Hadamard manifold. -/
lemma hyp_hadamard : IsHadamard hyp := by
  refine ⟨?_, sect⟩
  intro x v
  by_cases hv : v = 0
  · refine ⟨fun _ => x, ⟨contDiff_const, ?_⟩, rfl, ?_⟩
    · intro t a
      simp
    · simp [hv]
  · have hQ := Q_pos x v hv
    have hs : Real.sqrt (Q x v) ≠ 0 := (Real.sqrt_pos.mpr hQ).ne'
    exact ⟨geo (Real.sqrt (Q x v)) x v, geo_geodesic _ hs x v (Real.sq_sqrt hQ.le),
      geo_zero _ x v, geo_d_zero _ hs x v⟩

/-- The side length of the right isosceles triangle. -/
noncomputable def L : ℝ := Real.log (1 + Real.sqrt 2)

/-- The length of the hypotenuse. -/
noncomputable def d : ℝ := Real.log (2 + Real.sqrt 3)

/-- The parallel field along the first side. -/
noncomputable def V : ℝ → Fin 2 → ℝ :=
  fun t i => (![-2 * d / Real.sqrt 3 / Real.cosh L, 0] : Fin 2 → ℝ) i * Real.cosh (L * t) +
    (![0, d / Real.sqrt 3] : Fin 2 → ℝ) i

/-- Derivative of the parallel field. -/
lemma V_d (t : ℝ) : HasDerivAt V
    (fun i => (![-2 * d / Real.sqrt 3 / Real.cosh L, 0] : Fin 2 → ℝ) i * (Real.sinh (L * t) * L)) t := by
  rw [hasDerivAt_pi]
  intro i
  have h1 : HasDerivAt (fun t : ℝ => L * t) L t := by
    simpa using (hasDerivAt_id t).const_mul L
  have hc : HasDerivAt (fun t : ℝ => Real.cosh (L * t)) (Real.sinh (L * t) * L) t :=
    (Real.hasDerivAt_cosh (L * t)).comp t h1
  exact (hc.const_mul _).add_const _

/-- Numerical bounds. -/
lemma numerics : 0 < L ∧ d < Real.sqrt 3 * L ∧ Real.sinh L = 1 ∧ Real.cosh d = 2 ∧
    Real.sinh d = Real.sqrt 3 ∧ 0 < d := by
  have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have s2 : (1.41 : ℝ) < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have s3 : (1.73 : ℝ) < Real.sqrt 3 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have s3' : Real.sqrt 3 < (1.74 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have e1 : Real.exp 0.85 * Real.exp 0.15 = Real.exp 1 := by
    rw [← Real.exp_add]
    norm_num
  have e2 : Real.exp 1 * Real.exp 0.4 = Real.exp 1.4 := by
    rw [← Real.exp_add]
    norm_num
  have e3 := Real.add_one_le_exp (0.15 : ℝ)
  have e4 := Real.add_one_le_exp (0.4 : ℝ)
  have e5 := Real.exp_one_gt_d9
  have e6 := Real.exp_one_lt_d9
  have e7 := Real.exp_pos (0.85 : ℝ)
  have hL : (0.85 : ℝ) < L := by
    unfold L
    rw [Real.lt_log_iff_exp_lt (by positivity)]
    nlinarith
  have hd : d < 1.4 := by
    unfold d
    rw [Real.log_lt_iff_lt_exp (by positivity)]
    nlinarith
  have i2 : (1 + Real.sqrt 2)⁻¹ = Real.sqrt 2 - 1 :=
    inv_eq_of_mul_eq_one_right (by linear_combination h2)
  have i3 : (2 + Real.sqrt 3)⁻¹ = 2 - Real.sqrt 3 :=
    inv_eq_of_mul_eq_one_right (by linear_combination (-1 : ℝ) * h3)
  refine ⟨by linarith, by nlinarith, ?_, ?_, ?_, ?_⟩
  · unfold L
    rw [Real.sinh_log (by positivity), i2]
    ring
  · unfold d
    rw [Real.cosh_log (by positivity), i3]
    ring
  · unfold d
    rw [Real.sinh_log (by positivity), i3]
    ring
  · unfold d
    apply Real.log_pos
    linarith

end OMA.P_mo_485471

open OMA.P_mo_485471 in
theorem OMA.solution : type_of% @OMA.S_mo_485471.main := by
  intro H
  obtain ⟨hL, hdL, hsL, hcd, hsd, hd0⟩ := numerics
  have hL' : L ≠ 0 := hL.ne'
  have hd' : d ≠ 0 := hd0.ne'
  have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have h3' : Real.sqrt 3 ≠ 0 := by
    intro h
    rw [h] at h3
    norm_num at h3
  have hcL : Real.cosh L ≠ 0 := (Real.cosh_pos L).ne'
  have g1 : IsGeodesic hyp (geo L 0 ![L, 0]) := geo_geodesic L hL' _ _ (by simp [Q]; ring)
  have g2 : IsGeodesic hyp (geo d ![1, 0] ![-2 * d / Real.sqrt 3, d / Real.sqrt 3]) :=
    geo_geodesic d hd' _ _ (by
      simp [Q]
      field_simp
      linear_combination (2 : ℝ) * h3)
  have g3 : IsGeodesic hyp (geo L 0 ![0, L]) := geo_geodesic L hL' _ _ (by simp [Q]; ring)
  have par : IsParallelAlong hyp (geo L 0 ![L, 0]) V := by
    constructor
    · intro t
      exact (V_d t).differentiableAt
    · intro t a
      rw [(V_d t).deriv, geo_d L hL']
      simp only [chris, Fin.sum_univ_two, G00, G01, G10, G11, geo, V]
      have hc := Real.cosh_sq (L * t)
      have hD : (1 + Real.sinh (L * t) ^ 2) ≠ 0 := by positivity
      fin_cases a
      · simp
        field_simp
        rw [hc]
        ring
      · simp
  have e1 : geo d ![1, 0] ![-2 * d / Real.sqrt 3, d / Real.sqrt 3] 0 = geo L 0 ![L, 0] 1 := by
    rw [geo_zero]
    funext i
    fin_cases i
    · simp [geo, hsL]
      field_simp
    · simp [geo]
  have e2 : geo L 0 ![0, L] 1 = geo d ![1, 0] ![-2 * d / Real.sqrt 3, d / Real.sqrt 3] 1 := by
    funext i
    fin_cases i
    · simp [geo, hcd, hsd]
      field_simp
      ring
    · simp [geo, hsL, hsd]
      field_simp
  have e3 : V 1 = deriv (geo d ![1, 0] ![-2 * d / Real.sqrt 3, d / Real.sqrt 3]) 0 := by
    rw [geo_d_zero d hd']
    funext i
    fin_cases i
    · simp [V]
      field_simp
    · simp [V]
  have key := H 2 hyp hyp_hadamard _ _ _ _ _ _ V g1 rfl rfl g2 e1 rfl g3
    ((geo_zero _ _ _).trans (geo_zero _ _ _).symm) e2 par e3
  rw [geo_d_zero L hL', geo_d_zero L hL'] at key
  have k1 := congrFun key 1
  simp [V] at k1
  have : d = Real.sqrt 3 * L := by
    rw [← k1]
    field_simp
  linarith
