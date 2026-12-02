import OMAStatements.S_mo_447167
import Mathlib

theorem OMA.S_mo_447167.cubic_deriv (a b c d x : ℝ) :
    HasDerivAt (fun t : ℝ => a*t^3+b*t^2+c*t+d) (a*(3*x^2)+b*(2*x)+c) x := by
  have h := ((((hasDerivAt_pow 3 x).const_mul a).add ((hasDerivAt_pow 2 x).const_mul b)).add
    ((hasDerivAt_id x).const_mul c)).add_const d
  have h' := h.congr_deriv (show _ = a*(3*x^2)+b*(2*x)+c by norm_num)
  exact h'.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => by simp)

theorem OMA.S_mo_447167.one_d (a b c d δ₁ δ₂ : ℝ) (h1 : 0 < δ₁) (h2 : 0 < δ₂) (g : ℝ → ℝ)
    (hg : ∀ t, g t = a*t^3+b*t^2+c*t+d)
    (H0 : ∀ s, s ≠ 0 → |s| < δ₁ → g 0 < g (0+s))
    (H1 : ∀ s, s ≠ 0 → |s| < δ₂ → g 1 < g (1+s)) : False := by
  have hgf : g = fun t : ℝ => a*t^3+b*t^2+c*t+d := funext hg
  have lm : ∀ t0 δ, 0 < δ → (∀ s, s ≠ 0 → |s| < δ → g t0 < g (t0+s)) → IsLocalMin g t0 := by
    intro t0 δ hδ H
    refine Metric.eventually_nhds_iff.2 ⟨δ, hδ, fun y hy => ?_⟩
    rw [Real.dist_eq] at hy
    by_cases hyt : y = t0
    · rw [hyt]
    · have := H (y - t0) (sub_ne_zero.2 hyt) hy
      rw [add_sub_cancel] at this
      exact this.le
  have d0 := (lm 0 δ₁ h1 H0).hasDerivAt_eq_zero (by rw [hgf]; exact OMA.S_mo_447167.cubic_deriv a b c d 0)
  have d1 := (lm 1 δ₂ h2 H1).hasDerivAt_eq_zero (by rw [hgf]; exact OMA.S_mo_447167.cubic_deriv a b c d 1)
  have hc : c = 0 := by linarith
  have h3 : 3*a+2*b+c = 0 := by linarith
  set u := min δ₁ δ₂ / 2 with hu
  have upos : 0 < u := by positivity
  have u1 : |u| < δ₁ := by rw [abs_of_pos upos]; have := min_le_left δ₁ δ₂; linarith
  have u2 : |-u| < δ₂ := by rw [abs_neg, abs_of_pos upos]; have := min_le_right δ₁ δ₂; linarith
  have e1 := H0 u upos.ne' u1
  have e2 := H1 (-u) (neg_ne_zero.2 upos.ne') u2
  rw [hg, hg] at e1 e2
  have k1 : a*(0+u)^3+b*(0+u)^2+c*(0+u)+d - (a*0^3+b*0^2+c*0+d) = a*u^3+b*u^2 := by
    rw [hc]; ring
  have k2 : a*(1+ -u)^3+b*(1+ -u)^2+c*(1+ -u)+d - (a*1^3+b*1^2+c*1+d) = -(b*u^2) - a*u^3 := by
    linear_combination (-u + u^2) * h3 - u^2 * hc
  linarith

theorem OMA.solution : type_of% @OMA.S_mo_447167.main := by
  intro c p q hp hq
  by_contra hpq
  obtain ⟨ε₁, hε₁, H₁⟩ := hp
  obtain ⟨ε₂, hε₂, H₂⟩ := hq
  set u1 := q.1 - p.1
  set u2 := q.2 - p.2
  have hN : 0 < dist q p := dist_pos.2 (Ne.symm hpq)
  set r : ℝ → ℝ × ℝ := fun t => (p.1 + t*u1, p.2 + t*u2) with hr
  have r0 : r 0 = p := by simp [hr]
  have r1 : r 1 = q := by simp [hr, u1, u2]
  have rd : ∀ t0 s, dist (r (t0+s)) (r t0) = |s| * dist q p := by
    intro t0 s
    simp only [hr, Prod.dist_eq, Real.dist_eq]
    have e1 : p.1 + (t0 + s) * u1 - (p.1 + t0 * u1) = s * (q.1 - p.1) := by simp only [u1]; ring
    have e2 : p.2 + (t0 + s) * u2 - (p.2 + t0 * u2) = s * (q.2 - p.2) := by simp only [u2]; ring
    rw [e1, e2, abs_mul, abs_mul, ← mul_max_of_nonneg _ _ (abs_nonneg s)]
  have rne : ∀ t0 s, s ≠ 0 → r (t0+s) ≠ r t0 := by
    intro t0 s hs h
    have := rd t0 s
    rw [h, dist_self] at this
    have : |s| * dist q p ≠ 0 := mul_ne_zero (abs_ne_zero.2 hs) hN.ne'
    simp_all
  set g := fun t => OMA.S_mo_447167.cubic c (r t) with hgdef
  apply OMA.S_mo_447167.one_d
    (c 6 * u1^3 + c 7 * u1^2 * u2 + c 8 * u1 * u2^2 + c 9 * u2^3)
    (c 3 * u1^2 + c 4 * u1 * u2 + c 5 * u2^2 + 3 * c 6 * p.1 * u1^2 + 2 * c 7 * p.1 * u1 * u2
      + c 7 * p.2 * u1^2 + c 8 * p.1 * u2^2 + 2 * c 8 * p.2 * u1 * u2 + 3 * c 9 * p.2 * u2^2)
    (c 1 * u1 + c 2 * u2 + 2 * c 3 * p.1 * u1 + c 4 * p.1 * u2 + c 4 * p.2 * u1
      + 2 * c 5 * p.2 * u2 + 3 * c 6 * p.1^2 * u1 + c 7 * p.1^2 * u2 + 2 * c 7 * p.1 * p.2 * u1
      + 2 * c 8 * p.1 * p.2 * u2 + c 8 * p.2^2 * u1 + 3 * c 9 * p.2^2 * u2)
    (OMA.S_mo_447167.cubic c p)
    (ε₁ / dist q p) (ε₂ / dist q p) (div_pos hε₁ hN) (div_pos hε₂ hN) g
  · intro t
    simp only [hgdef, hr, OMA.S_mo_447167.cubic]
    ring
  · intro s hs hsl
    have := H₁ (r (0+s)) (r0 ▸ rne 0 s hs) (by
      rw [← r0, rd]; rwa [lt_div_iff₀ hN] at hsl)
    simpa [hgdef, r0] using this
  · intro s hs hsl
    have := H₂ (r (1+s)) (r1 ▸ rne 1 s hs) (by
      rw [← r1, rd]; rwa [lt_div_iff₀ hN] at hsl)
    simpa [hgdef, r1] using this

