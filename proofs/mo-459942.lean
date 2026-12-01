import OMAStatements.S_mo_459942
import Mathlib

open OMA.S_mo_459942 Real Set

private lemma flat {f : ℝ → ℝ} {M : ℝ} (h : ConvexOn ℝ univ f) (hm : ∀ t, f t ≤ M) (x y : ℝ) : f x ≤ f y := by
  by_contra! hh
  let a := (f x - f y)/(M-f y+1)
  have hd : 0 < M - f y + 1 := by linarith [hm y]
  have ha : 0 < a := div_pos (sub_pos.mpr hh) hd
  have h1 : a ≤ 1 := (div_le_one hd).2 (by linarith [hm x])
  let z := (x-(1-a)*y)/a
  have he : (1-a)*y+a*z=x := by dsimp [z]; field_simp; ring
  have hh' := h.2 (x := y) (mem_univ _) (y := z) (mem_univ _) (sub_nonneg.mpr h1) ha.le (sub_add_cancel _ _)
  simp only [smul_eq_mul, he] at hh'
  have he' : a*(M-f y+1)=f x-f y := div_mul_cancel₀ _ hd.ne'
  nlinarith [mul_le_mul_of_nonneg_left (hm z) ha.le]

theorem OMA.solution : type_of% @OMA.S_mo_459942.main := by
  rintro ⟨u, hu, hs, C, hC, hb⟩
  let v := fun t : ℝ => cosh t * u (sinh t)
  have du (x : ℝ) := (hu.differentiable (by decide) x).hasDerivAt
  have hdu : ContDiff ℝ 1 (deriv u) := hu.deriv'
  have ddu (x : ℝ) := (hdu.differentiable (by decide) x).hasDerivAt
  have dv (t : ℝ) : HasDerivAt v (sinh t * u (sinh t) + cosh t * (deriv u (sinh t) * cosh t)) t := by
    exact (hasDerivAt_cosh t).mul ((du _).comp t (hasDerivAt_sinh t))
  have eqv : deriv v = fun t => sinh t * u (sinh t) + cosh t * (deriv u (sinh t) * cosh t) := funext fun t => (dv t).deriv
  have ddv (t : ℝ) : HasDerivAt (deriv v) (cosh t * op u (sinh t)) t := by
    rw [eqv]
    apply (((hasDerivAt_sinh t).mul ((du _).comp t (hasDerivAt_sinh t))).add ((hasDerivAt_cosh t).mul (((ddu _).comp t (hasDerivAt_sinh t)).mul (hasDerivAt_cosh t)))).congr_deriv
    simp only [op, Function.comp_apply, Pi.mul_apply]
    linear_combination (deriv (deriv u) (sinh t) * cosh t) * (cosh_sq_sub_sinh_sq t)
  have bounds (t : ℝ) : 0 ≤ v t ∧ v t * cosh t ≤ C := by
    obtain ⟨hl, hr⟩ := hb (sinh t)
    have hd : 0 < sinh t ^ 2 + 1 := by positivity
    have hp : 0 < u (sinh t) := pos_of_mul_pos_right (lt_of_lt_of_le (one_div_pos.mpr hd) hr) hC.le
    have hl' := (le_div_iff₀ hd).1 hl
    simp only [div_mul_eq_mul_div, one_mul] at hl'
    have hh := (div_le_iff₀ hC).1 hl'
    dsimp [v]; constructor
    · exact mul_nonneg (cosh_pos _).le hp.le
    · calc
        _ = u (sinh t) * cosh t ^ 2 := by ring
        _ ≤ C := by rw [cosh_sq]; simpa using hh
  have b (t : ℝ) : v t ≤ C := by nlinarith [(bounds t).2, mul_nonneg (bounds t).1 (sub_nonneg.mpr (one_le_cosh t))]
  have const (t : ℝ) : v 0 ≤ v t := by
    rcases hs with hs | hs
    · apply flat (M := C) _ b
      apply convexOn_of_deriv2_nonneg convex_univ
      · intro x _; exact (dv x).continuousAt.continuousWithinAt
      · intro x _; exact (dv x).differentiableAt.differentiableWithinAt
      · intro x _; exact (ddv x).differentiableAt.differentiableWithinAt
      · intro x _; change 0 ≤ deriv (deriv v) x; rw [(ddv x).deriv]; exact mul_nonneg (cosh_pos _).le (hs _)
    · let w := fun x => -v x
      have dw (x : ℝ) : HasDerivAt w (-(deriv v x)) x := by rw [(dv x).deriv]; exact (dv x).neg
      have ddw (x : ℝ) : HasDerivAt (deriv w) (-(cosh x * op u (sinh x))) x := by
        rw [show deriv w = fun t => -(deriv v t) from funext fun t => (dw t).deriv]; exact (ddv x).neg
      have cv : ConvexOn ℝ univ w := by
        apply convexOn_of_deriv2_nonneg convex_univ
        · intro x _; exact (dw x).continuousAt.continuousWithinAt
        · intro x _; exact (dw x).differentiableAt.differentiableWithinAt
        · intro x _; exact (ddw x).differentiableAt.differentiableWithinAt
        · intro x _; change 0 ≤ deriv (deriv w) x; rw [(ddw x).deriv]; exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (cosh_pos _).le (hs _))
      exact neg_le_neg_iff.mp (flat cv (M := 0) (fun x => neg_nonpos.mpr (bounds x).1) t 0)
  have h0 := (hb 0).2
  simp at h0
  have hv : v 0 = u 0 := by simp [v]
  let t := arsinh (C^2+1)
  have ht : sinh t = C^2+1 := sinh_arsinh _
  have ht' : C^2 < cosh t := by linarith [sinh_lt_cosh t]
  have h := mul_le_mul_of_nonneg_right (const t) (cosh_pos t).le
  rw [hv] at h
  nlinarith [mul_le_mul_of_nonneg_right (le_trans h (bounds t).2) hC.le, mul_le_mul_of_nonneg_right h0 (cosh_pos t).le]
