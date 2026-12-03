import OMAStatements.S_mo_330359
import Mathlib

private noncomputable def L1 (x : ℝ) : ℝ :=
  1 + Real.exp x * (Real.log x + x⁻¹)

private noncomputable def L2 (x : ℝ) : ℝ :=
  Real.exp x * (Real.log x + 2 * x⁻¹ - x⁻¹ ^ 2)

private lemma hasDerivAt_L {x : ℝ} (hx : 0 < x) :
    HasDerivAt OMA.S_mo_330359.L (L1 x) x := by
  have h1 : HasDerivAt (fun y : ℝ => y) 1 x := hasDerivAt_id x
  have h2 : HasDerivAt Real.exp (Real.exp x) x := Real.hasDerivAt_exp x
  have h3 : HasDerivAt Real.log x⁻¹ x := Real.hasDerivAt_log hx.ne'
  have h := h1.add (h2.mul h3)
  have heq : 1 + (Real.exp x * Real.log x + Real.exp x * x⁻¹) = L1 x := by
    dsimp [L1]
    ring
  rw [heq] at h
  exact h

private lemma hasDerivAt_L1 {x : ℝ} (hx : 0 < x) :
    HasDerivAt L1 (L2 x) x := by
  have h1 : HasDerivAt (fun _ : ℝ => (1 : ℝ)) 0 x := hasDerivAt_const x 1
  have h2 : HasDerivAt Real.exp (Real.exp x) x := Real.hasDerivAt_exp x
  have h3 : HasDerivAt Real.log x⁻¹ x := Real.hasDerivAt_log hx.ne'
  have h4 : HasDerivAt (fun y : ℝ => y⁻¹) (-(x ^ 2)⁻¹) x := hasDerivAt_inv hx.ne'
  have h := h1.add (h2.mul (h3.add h4))
  dsimp only [Pi.add_apply] at h
  have heq : 0 + (Real.exp x * (Real.log x + x⁻¹) + Real.exp x * (x⁻¹ + -(x ^ 2)⁻¹)) = L2 x := by
    dsimp [L2]
    field_simp [hx.ne']
    ring
  rw [heq] at h
  exact h

private lemma L_ode {x : ℝ} (hx : 0 < x) :
    x * L2 x - (2 * x - 1) * L1 x + (x - 1) * OMA.S_mo_330359.L x = x ^ 2 - 3 * x + 1 := by
  dsimp [OMA.S_mo_330359.L, L1, L2]
  field_simp [hx.ne']
  ring

theorem OMA.solution : type_of% @OMA.S_mo_330359.main := by
  intro f f' f'' hdiff
  constructor
  · rintro ⟨hode, hf1, hf2⟩ x hx
    let g : ℝ → ℝ := fun y => f y - OMA.S_mo_330359.L y
    let g' : ℝ → ℝ := fun y => f' y - L1 y
    let g'' : ℝ → ℝ := fun y => f'' y - L2 y
    let h : ℝ → ℝ := fun y => Real.exp (-y) * g y
    let h' : ℝ → ℝ := fun y => Real.exp (-y) * (g' y - g y)
    have hg : ∀ y, 0 < y → HasDerivAt g (g' y) y := fun y hy =>
      (hdiff y hy).1.sub (hasDerivAt_L hy)
    have hg' : ∀ y, 0 < y → HasDerivAt g' (g'' y) y := fun y hy =>
      (hdiff y hy).2.sub (hasDerivAt_L1 hy)
    have hgode : ∀ y, 0 < y → y * g'' y - (2 * y - 1) * g' y + (y - 1) * g y = 0 := by
      intro y hy
      have h1 := hode y hy
      have h2 := L_ode hy
      dsimp [g, g', g'']
      linarith
    have hh : ∀ y, 0 < y → HasDerivAt h (h' y) y := by
      intro y hy
      have hexp : HasDerivAt (fun z : ℝ => Real.exp (-z)) (-Real.exp (-y)) y := by
        have h0 := (Real.hasDerivAt_exp (-y)).comp y (hasDerivAt_neg y)
        simpa [Function.comp_def] using h0
      have hd := hexp.mul (hg y hy)
      have heq : -Real.exp (-y) * g y + Real.exp (-y) * g' y = h' y := by
        dsimp [h']
        ring
      rw [heq] at hd
      exact hd
    have hxh' : ∀ y, 0 < y → HasDerivAt (fun z : ℝ => z * h' z) 0 y := by
      intro y hy
      have hexp : HasDerivAt (fun z : ℝ => Real.exp (-z)) (-Real.exp (-y)) y := by
        have h0 := (Real.hasDerivAt_exp (-y)).comp y (hasDerivAt_neg y)
        simpa [Function.comp_def] using h0
      have hh' : HasDerivAt h' (Real.exp (-y) * (g'' y - 2 * g' y + g y)) y := by
        have hd := hexp.mul ((hg' y hy).sub (hg y hy))
        have heq : -Real.exp (-y) * (g' y - g y) + Real.exp (-y) * (g'' y - g' y) =
            Real.exp (-y) * (g'' y - 2 * g' y + g y) := by ring
        rw [heq] at hd
        exact hd
      have hd := (hasDerivAt_id y).mul hh'
      have heq : 1 * h' y + y * (Real.exp (-y) * (g'' y - 2 * g' y + g y)) = 0 := by
        have h0 := hgode y hy
        dsimp [h']
        have : 1 * (Real.exp (-y) * (g' y - g y)) +
            y * (Real.exp (-y) * (g'' y - 2 * g' y + g y)) =
            Real.exp (-y) * (y * g'' y - (2 * y - 1) * g' y + (y - 1) * g y) := by ring
        rw [this, h0, mul_zero]
      rw [heq] at hd
      exact hd
    have hconst1 : ∀ y, 0 < y → y * h' y = 1 * h' 1 := by
      intro y hy
      exact is_const_of_deriv_eq_zero (convex_Ioi (0 : ℝ))
        (fun z hz => (hxh' z hz).differentiableAt.differentiableWithinAt)
        (fun z hz => (hxh' z hz).deriv) hy (by norm_num : (0 : ℝ) < 1)
    have hg1 : g 1 = 0 := by
      dsimp [g, OMA.S_mo_330359.L]
      rw [hf1, Real.log_one]
      ring
    have hg''1 : g'' 1 = 0 := by
      dsimp [g'', L2]
      rw [hf2, Real.log_one]
      ring
    have hg'1 : g' 1 = 0 := by
      have h0 := hgode 1 (by norm_num)
      linarith
    have hh'0 : ∀ y, 0 < y → h' y = 0 := by
      intro y hy
      have h1 := hconst1 y hy
      have hh'1 : h' 1 = 0 := by
        dsimp [h']
        rw [hg'1, hg1]
        ring
      rw [hh'1, mul_zero] at h1
      exact (mul_eq_zero.mp h1).resolve_left hy.ne'
    have hconst2 : h x = h 1 :=
      is_const_of_deriv_eq_zero (convex_Ioi (0 : ℝ))
        (fun z hz => (hh z hz).differentiableAt.differentiableWithinAt)
        (fun z hz => by rw [(hh z hz).deriv, hh'0 z hz]) hx (by norm_num : (0 : ℝ) < 1)
    have hh1 : h 1 = 0 := by
      dsimp [h]
      rw [hg1, mul_zero]
    rw [hh1] at hconst2
    have hgx : g x = 0 := (mul_eq_zero.mp hconst2).resolve_left (Real.exp_ne_zero (-x))
    dsimp [g] at hgx
    linarith
  · intro hfg
    have hf' : ∀ x, 0 < x → f' x = L1 x := by
      intro x hx
      have hev : f =ᶠ[nhds x] OMA.S_mo_330359.L :=
        Filter.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds hx) (fun y hy => hfg y hy)
      exact ((hdiff x hx).1.congr_of_eventuallyEq hev.symm).unique (hasDerivAt_L hx)
    have hf'' : ∀ x, 0 < x → f'' x = L2 x := by
      intro x hx
      have hev : f' =ᶠ[nhds x] L1 :=
        Filter.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds hx) (fun y hy => hf' y hy)
      exact ((hdiff x hx).2.congr_of_eventuallyEq hev.symm).unique (hasDerivAt_L1 hx)
    refine ⟨fun x hx => ?_, ?_, ?_⟩
    · rw [hf'' x hx, hf' x hx, hfg x hx]
      exact L_ode hx
    · rw [hfg 1 (by norm_num)]
      dsimp [OMA.S_mo_330359.L]
      rw [Real.log_one]
      ring
    · rw [hf'' 1 (by norm_num)]
      dsimp [L2]
      rw [Real.log_one]
      ring
