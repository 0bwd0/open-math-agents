import OMAStatements.S_mo_43552
import Mathlib

/-!
# MathOverflow 43552: ray–torus intersection via the quartic, with the bounding prefilter

For `q = p + t d`, write `ρ = √(q.x² + q.y²)`. The quartic evaluates to
`(|q|² + R² - r²)² - 4R²ρ²`, which factors as
`(|q|² + R² - r² - 2Rρ)(|q|² + R² - r² + 2Rρ)`. The first factor vanishes iff `q` is on the torus;
the second never vanishes since `(ρ + R)² + q.z² ≥ R² > r²`. The quartic has leading coefficient
`|d|⁴ ≠ 0`, so its roots are exactly its zeros.

The prefilter `mayHit` is a necessary condition: a torus point satisfies `|q|² ≤ (R + r)²`, so
`u = |d|² t + p·d` satisfies `u² ≤ disc`, and `|q.z| ≤ r` gives
`||d|² p.z - (p·d) d.z| = ||d|² q.z - u d.z| ≤ |d|² r + |d.z| √disc`.
-/

open Polynomial OMA.S_mo_43552

theorem OMA.solution : type_of% @OMA.S_mo_43552.main := by
  intro R r hr hrR p d ha ray
  ext t
  set X : ℝ := p.x + t * d.x with hX
  set Y : ℝ := p.y + t * d.y with hY
  set Z : ℝ := p.z + t * d.z with hZ
  set ρ : ℝ := Real.sqrt (X ^ 2 + Y ^ 2) with hρ
  have hρ0 : 0 ≤ ρ := Real.sqrt_nonneg _
  have hρ2 : ρ ^ 2 = X ^ 2 + Y ^ 2 := Real.sq_sqrt (by positivity)
  have hR : 0 < R := by linarith
  have htorus : onTorus R r (atParam p d t) ↔ (ρ - R) ^ 2 + Z ^ 2 = r ^ 2 := Iff.rfl
  have heval : (quartic R r p d).eval t =
      (X ^ 2 + Y ^ 2 + Z ^ 2 + R ^ 2 - r ^ 2) ^ 2 - 4 * R ^ 2 * (X ^ 2 + Y ^ 2) := by
    simp only [quartic, dot, eval_add, eval_mul, eval_C, eval_pow, eval_X, hX, hY, hZ]
    ring
  have hq0 : quartic R r p d ≠ 0 := by
    intro h
    have h4 := congrArg (fun P : ℝ[X] => P.coeff 4) h
    simp only [quartic, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C] at h4
    norm_num at h4
    first | linarith | nlinarith [h4, ha]
  have htor : onTorus R r (atParam p d t) ↔ (quartic R r p d).eval t = 0 := by
    rw [htorus, heval]
    constructor
    · intro h
      have hw : X ^ 2 + Y ^ 2 + Z ^ 2 + R ^ 2 - r ^ 2 = 2 * R * ρ := by
        linear_combination h - hρ2
      rw [hw]
      linear_combination 4 * R ^ 2 * hρ2
    · intro h
      have hfac : (X ^ 2 + Y ^ 2 + Z ^ 2 + R ^ 2 - r ^ 2 - 2 * R * ρ) *
          (X ^ 2 + Y ^ 2 + Z ^ 2 + R ^ 2 - r ^ 2 + 2 * R * ρ) = 0 := by
        linear_combination h - 4 * R ^ 2 * hρ2
      rcases mul_eq_zero.mp hfac with h1 | h1
      · linear_combination h1 + hρ2
      · exfalso
        have hRr : 0 < R ^ 2 - r ^ 2 := by nlinarith
        nlinarith [sq_nonneg Z, mul_nonneg hR.le hρ0, sq_nonneg ρ, hρ2, h1, hRr]
  have hmay : onTorus R r (atParam p d t) → mayHit R r p d := by
    rw [htorus]
    intro h
    have hz : Z ^ 2 ≤ r ^ 2 := by linarith [sq_nonneg (ρ - R)]
    have h' : (ρ - R) ^ 2 ≤ r ^ 2 := by linarith [sq_nonneg Z]
    have hρle : ρ ≤ R + r := by
      by_contra hc
      push Not at hc
      have h1 : 0 < ρ - R - r := by linarith
      have h2 : 0 < ρ - R + r := by linarith
      have h3 : (ρ - R) ^ 2 - r ^ 2 = (ρ - R - r) * (ρ - R + r) := by ring
      have := mul_pos h1 h2
      linarith
    have hexp : ρ ^ 2 + Z ^ 2 = 2 * R * ρ - R ^ 2 + r ^ 2 := by linear_combination h
    have hSeq : X ^ 2 + Y ^ 2 + Z ^ 2 = dot d d * t ^ 2 + 2 * dot p d * t + dot p p := by
      simp only [dot, hX, hY, hZ]; ring
    have hS : dot d d * t ^ 2 + 2 * dot p d * t + dot p p ≤ (R + r) ^ 2 := by
      rw [← hSeq]
      have hm := mul_le_mul_of_nonneg_left hρle hR.le
      have e2 : (R + r) ^ 2 = R ^ 2 + 2 * R * r + r ^ 2 := by ring
      rw [e2]
      linarith
    set u : ℝ := dot d d * t + dot p d with hu
    have hu2 : u ^ 2 ≤ (dot p d) ^ 2 - dot d d * (dot p p - (R + r) ^ 2) := by
      have := mul_nonneg ha.le (sub_nonneg.mpr hS)
      have key : (dot p d) ^ 2 - dot d d * (dot p p - (R + r) ^ 2) - u ^ 2 =
          dot d d * ((R + r) ^ 2 - (dot d d * t ^ 2 + 2 * dot p d * t + dot p p)) := by
        rw [hu]; ring
      linarith
    have hu' : |u| ≤ Real.sqrt ((dot p d) ^ 2 - dot d d * (dot p p - (R + r) ^ 2)) :=
      Real.abs_le_sqrt hu2
    have hZr : |Z| ≤ r := by
      rw [← Real.sqrt_sq hr.le, ← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt hz
    show 0 ≤ (dot p d) ^ 2 - dot d d * (dot p p - (R + r) ^ 2) ∧
      |dot d d * p.z - dot p d * d.z| ≤
        dot d d * r + |d.z| * Real.sqrt ((dot p d) ^ 2 - dot d d * (dot p p - (R + r) ^ 2))
    refine ⟨le_trans (sq_nonneg u) hu2, ?_⟩
    have e : dot d d * p.z - dot p d * d.z = dot d d * Z - u * d.z := by
      rw [hu, hZ]; ring
    calc |dot d d * p.z - dot p d * d.z| = |dot d d * Z - u * d.z| := by rw [e]
      _ ≤ |dot d d * Z| + |u * d.z| := abs_sub _ _
      _ = dot d d * |Z| + |u| * |d.z| := by rw [abs_mul, abs_mul, abs_of_pos ha]
      _ ≤ dot d d * r + Real.sqrt ((dot p d) ^ 2 - dot d d * (dot p p - (R + r) ^ 2)) * |d.z| :=
          add_le_add (mul_le_mul_of_nonneg_left hZr ha.le)
            (mul_le_mul_of_nonneg_right hu' (abs_nonneg _))
      _ = _ := by ring
  simp only [hits, Set.mem_setOf_eq]
  split_ifs with hm
  · simp only [Set.mem_setOf_eq, Multiset.mem_toFinset, mem_roots hq0, IsRoot.def, htor]
  · simp only [Set.mem_empty_iff_false, false_iff, not_and]
    intro h
    exact absurd (hmay h) hm
