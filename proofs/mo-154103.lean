import OMAStatements.S_mo_154103
import Mathlib

/-!
# MathOverflow 154103: the two expansivity notions are not equivalent

We refute the claimed equivalence with the flow on `X = [1, 2] × S¹` given by
`φ t (r, z) = (r, z · exp (i r t))` (rotation with angular speed `r`).

* Bowen–Walters fails: for `x = (1, 1)`, `y = (1 + d, 1)` and the linear time change
  `s t = t / (1 + d)`, the orbits stay at distance `d` forever, yet `y` is not on the orbit of `x`.
* The quoted Katok–Hasselblatt property holds with `δ = 1`: the self-tracking bound
  forces `|r (t - s t)| < π / 2` for all `t` (a continuity / intermediate value argument, since
  `cos` must stay `≥ 1/2`), and the cross-tracking bound then forces `|(r - r') t| < 2π` for all
  `t`, so `r = r'` and `y` lies on the circle orbit of `x`.
-/

namespace OMA.MO154103

open Real

/-- The phase space `[1, 2] × S¹`. -/
abbrev X := ↥(Set.Icc (1 : ℝ) 2) × Circle

instance : CompactSpace (Set.Icc (1 : ℝ) 2) := isCompact_iff_compactSpace.mp isCompact_Icc

/-- Rotation of the circle with angular speed `r`. -/
noncomputable def φ : Flow ℝ X where
  toFun t p := (p.1, p.2 * Circle.exp (p.1.1 * t))
  cont' := by
    show Continuous fun q : ℝ × X => ((q.2.1, q.2.2 * Circle.exp (q.2.1.1 * q.1)) : X)
    exact (continuous_snd.fst).prodMk (continuous_snd.snd.mul (Circle.exp.continuous.comp
      ((continuous_subtype_val.comp continuous_snd.fst).mul continuous_fst)))
  map_add' t₁ t₂ p := by
    ext1
    · rfl
    · show p.2 * Circle.exp (p.1.1 * (t₁ + t₂)) =
        p.2 * Circle.exp (p.1.1 * t₂) * Circle.exp (p.1.1 * t₁)
      rw [mul_add, Circle.exp_add, mul_assoc, mul_comm (Circle.exp _)]
  map_zero' p := by
    ext1
    · rfl
    · show p.2 * Circle.exp (p.1.1 * 0) = p.2
      simp

lemma φ_apply (t : ℝ) (p : X) : φ t p = (p.1, p.2 * Circle.exp (p.1.1 * t)) := rfl

lemma dist_circle (z w : Circle) : dist z w = ‖(z : ℂ) - w‖ := by
  rw [← dist_eq_norm]; rfl

lemma dist_sq (z : Circle) (a b : ℝ) :
    dist (z * Circle.exp a) (z * Circle.exp b) ^ 2 = 2 - 2 * Real.cos (a - b) := by
  rw [dist_circle, Circle.coe_mul, Circle.coe_mul, ← mul_sub, norm_mul, Circle.norm_coe, one_mul,
    Circle.coe_exp, Circle.coe_exp, Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im]
  rw [Real.cos_sub]
  linear_combination Real.sin_sq_add_cos_sq a + Real.sin_sq_add_cos_sq b

lemma cos_ge (z : Circle) (a b : ℝ) (h : dist (z * Circle.exp a) (z * Circle.exp b) ≤ 1) :
    1 / 2 ≤ Real.cos (a - b) := by
  have h1 := dist_sq z a b
  have h2 := dist_nonneg (x := z * Circle.exp a) (y := z * Circle.exp b)
  nlinarith

/-- A continuous real function whose cosine stays `≥ 1/2` and that starts in `(-π/2, π/2)`
stays in `(-π/2, π/2)`. -/
lemma stays (f : ℝ → ℝ) (hf : Continuous f) (h0 : |f 0| < π / 2)
    (h : ∀ t, 1 / 2 ≤ Real.cos (f t)) : ∀ t, |f t| < π / 2 := by
  intro t
  by_contra hcon
  push Not at hcon
  have hpc : IsPreconnected (Set.range f) := isPreconnected_range hf
  have h0' := abs_lt.mp h0
  rcases le_or_gt 0 (f t) with hpos | hneg
  · rw [abs_of_nonneg hpos] at hcon
    obtain ⟨t', ht'⟩ : π / 2 ∈ Set.range f :=
      hpc.Icc_subset ⟨0, rfl⟩ ⟨t, rfl⟩ ⟨by linarith, hcon⟩
    have := h t'
    rw [ht', Real.cos_pi_div_two] at this
    norm_num at this
  · rw [abs_of_neg hneg] at hcon
    obtain ⟨t', ht'⟩ : -(π / 2) ∈ Set.range f :=
      hpc.Icc_subset ⟨t, rfl⟩ ⟨0, rfl⟩ ⟨by linarith, by linarith⟩
    have := h t'
    rw [ht', Real.cos_neg, Real.cos_pi_div_two] at this
    norm_num at this

lemma KH : OMA.S_mo_154103.KatokHasselblattAsQuoted φ := by
  refine ⟨1, one_pos, ?_⟩
  rintro ⟨⟨r, hr⟩, z⟩ ⟨⟨r', hr'⟩, w⟩ s hs hs0 hself hcross
  obtain ⟨c, hc1, hc2, hwc⟩ : ∃ c : ℝ, -π < c ∧ c ≤ π ∧ w = z * Circle.exp c := by
    refine ⟨Complex.arg ((z⁻¹ * w : Circle) : ℂ), Complex.neg_pi_lt_arg _, Complex.arg_le_pi _, ?_⟩
    have hexp : Circle.exp (Complex.arg ((z⁻¹ * w : Circle) : ℂ)) = z⁻¹ * w := by
      apply Circle.ext
      rw [Circle.coe_exp]
      have := Complex.norm_mul_exp_arg_mul_I ((z⁻¹ * w : Circle) : ℂ)
      rw [Circle.norm_coe, Complex.ofReal_one, one_mul] at this
      exact this
    rw [hexp, mul_inv_cancel_left]
  subst hwc
  have hS : ∀ t, 1 / 2 ≤ Real.cos (r * t - r * s t) := by
    intro t
    have := hself t
    rw [φ_apply, φ_apply, Prod.dist_eq] at this
    exact cos_ge z _ _ ((le_max_right _ _).trans this)
  have hC : ∀ t, 1 / 2 ≤ Real.cos (r * t - (c + r' * s t)) := by
    intro t
    have := hcross t
    rw [φ_apply, φ_apply, Prod.dist_eq] at this
    have h2 := (le_max_right _ _).trans this
    simp only at h2
    rw [mul_assoc, ← Circle.exp_add] at h2
    exact cos_ge z _ _ h2
  have hcs : |c| < π / 2 := by
    have := hC 0
    rw [hs0] at this
    simp only [mul_zero, add_zero, zero_add, zero_sub, Real.cos_neg] at this
    rw [abs_lt]
    constructor
    · by_contra hcon
      push Not at hcon
      have := Real.cos_nonpos_of_pi_div_two_le_of_le (x := -c) (by linarith) (by linarith)
      rw [Real.cos_neg] at this
      linarith
    · by_contra hcon
      push Not at hcon
      have := Real.cos_nonpos_of_pi_div_two_le_of_le (x := c) hcon (by linarith)
      linarith
  have hf := stays (fun t => r * t - r * s t)
    ((continuous_const.mul continuous_id).sub (continuous_const.mul hs))
    (by simp [hs0]; positivity) hS
  have hg := stays (fun t => r * t - (c + r' * s t))
    ((continuous_const.mul continuous_id).sub (continuous_const.add (continuous_const.mul hs)))
    (by simpa [hs0] using hcs) hC
  have hrr : r = r' := by
    by_contra hne
    have hne' : r - r' ≠ 0 := sub_ne_zero.mpr hne
    set t := 10 / (r - r') with ht
    have h10 : (r - r') * t = 10 := by rw [ht]; field_simp
    have hft := hf t
    have hgt := hg t
    try simp only at hft hgt
    set u := t - s t with hu
    have hru : r * t - r * s t = r * u := by rw [hu]; ring
    rw [hru, abs_mul, abs_of_pos (by linarith [hr.1] : (0 : ℝ) < r)] at hft
    have hu' : |u| < π / 2 := by
      have : |u| ≤ r * |u| := le_mul_of_one_le_left (abs_nonneg u) hr.1
      linarith
    have hu2 := abs_lt.mp hu'
    have hg2 := abs_lt.mp hgt
    have hc2' := abs_lt.mp hcs
    have hr'0 : 0 < r' := by linarith [hr'.1]
    have hA : r' * u < π := by
      nlinarith [mul_pos hr'0 (by linarith : (0 : ℝ) < π / 2 - u), hr'.2, Real.pi_pos]
    have hB : -π < r' * u := by
      nlinarith [mul_pos hr'0 (by linarith : (0 : ℝ) < u + π / 2), hr'.2, Real.pi_pos]
    have hkey : (r - r') * t = (r * t - (c + r' * s t)) + c - r' * u := by rw [hu]; ring
    have := Real.pi_le_four
    linarith
  subst hrr
  refine ⟨c / r, ?_⟩
  rw [φ_apply]
  have hr0 : r ≠ 0 := by linarith [hr.1]
  ext1
  · rfl
  · show z * Circle.exp c = z * Circle.exp (r * (c / r))
    rw [mul_div_cancel₀ c hr0]

lemma notBW : ¬ OMA.S_mo_154103.BowenWalters φ := by
  intro h
  obtain ⟨δ, hδ, hδ'⟩ := h 1 one_pos
  set d := min δ 1 with hd
  have hd0 : 0 < d := lt_min hδ one_pos
  have hd1 : d ≤ 1 := min_le_right _ _
  have hdδ : d ≤ δ := min_le_left _ _
  have hr' : (1 + d) ∈ Set.Icc (1 : ℝ) 2 := ⟨by linarith, by linarith⟩
  have h1 : (1 : ℝ) ∈ Set.Icc (1 : ℝ) 2 := ⟨le_rfl, by norm_num⟩
  have hne : (1 + d) ≠ 0 := by linarith
  obtain ⟨t₀, -, ht₀⟩ := hδ' (⟨1, h1⟩, 1) (⟨1 + d, hr'⟩, 1) (fun t => t / (1 + d))
    (continuous_id.div_const _) (by simp) (by
      intro t
      rw [φ_apply, φ_apply, Prod.dist_eq]
      apply max_le
      · show dist (1 : ℝ) (1 + d) ≤ δ
        rw [Real.dist_eq, show (1 : ℝ) - (1 + d) = -d by ring, abs_neg, abs_of_pos hd0]
        exact hdδ
      · show dist (1 * Circle.exp (1 * t)) (1 * Circle.exp ((1 + d) * (t / (1 + d)))) ≤ δ
        rw [mul_div_cancel₀ t hne]
        simp only [one_mul, dist_self]
        exact hδ.le)
  have := congrArg (fun p : X => p.1.1) ht₀
  simp only [φ_apply] at this
  linarith

end OMA.MO154103

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_154103.main) := by
  intro h
  unfold OMA.S_mo_154103.claim at h
  exact OMA.MO154103.notBW ((h OMA.MO154103.X OMA.MO154103.φ).mpr OMA.MO154103.KH)
