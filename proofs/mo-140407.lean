import OMAStatements.S_mo_140407
import Mathlib

open MeasureTheory Real OMA.S_mo_140407

theorem OMA.solution : type_of% @OMA.S_mo_140407.main := by
  intro lam eta L a hl he
  apply csSup_le
  · exact ⟨_, fun _ => 0, (LipschitzWith.const (0 : ℝ)).weaken bot_le, rfl, rfl⟩
  rintro _ ⟨u, hu, ha, rfl⟩
  have hc := hu.continuous
  have hL : 0 ≤ (L : ℝ) := L.coe_nonneg
  let K := fun t : ℝ => t * L * |a| + (t * L)^2 / lam
  have hg (t h : ℝ) (ht : 0 ≤ t) : t * |u h| ≤ K t + lam / 4 * h^2 := by
    have hd := hu.dist_le_mul h a
    rw [Real.dist_eq, ha, sub_zero, Real.dist_eq] at hd
    have h1 := mul_le_mul_of_nonneg_left (abs_sub h a) hL
    have h2 := mul_le_mul_of_nonneg_left (hd.trans h1) ht
    have h3 : t * (L : ℝ) * |h| ≤ (t * L)^2 / lam + lam / 4 * h^2 := by
      rw [← sub_le_iff_le_add, le_div_iff₀ hl]
      have hs := sq_nonneg (lam * |h| - 2*t*L)
      ring_nf at hs ⊢
      rw [sq_abs] at hs
      linarith
    dsimp [K]
    linarith
  let w := fun h : ℝ => Real.exp (-(lam / 2) * h^2)
  let den := fun h : ℝ => Real.exp (-eta * u h) * w h
  have hdpos (h : ℝ) : 0 < den h := mul_pos (Real.exp_pos _) (Real.exp_pos _)
  have hbound (t h : ℝ) (ht : 0 ≤ t) : Real.exp (t * |u h|) * w h ≤ Real.exp (K t) * Real.exp (-(lam / 4) * h^2) := by
    dsimp [w]; rw [← Real.exp_add, ← Real.exp_add]; apply Real.exp_le_exp.mpr; linarith [hg t h ht]
  have hneg (h : ℝ) : -eta * u h ≤ eta * |u h| := by nlinarith [mul_nonneg he.le (sub_nonneg.mpr (neg_abs_le (u h)))]
  have di : Integrable den := by
    apply ((integrable_exp_neg_mul_sq (show 0 < lam / 4 by positivity)).const_mul (Real.exp (K eta))).mono'
    · dsimp [den,w]; fun_prop
    · filter_upwards with h
      rw [Real.norm_eq_abs, abs_of_pos (hdpos h)]
      exact (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (hneg h)) (Real.exp_nonneg _)).trans (hbound eta h he.le)
  let num := fun h : ℝ => u h * Real.exp (-eta * u h) * w h
  have ni : Integrable num := by
    apply ((integrable_exp_neg_mul_sq (show 0 < lam / 4 by positivity)).const_mul (Real.exp (K (1+eta)))).mono'
    · dsimp [num,w]; fun_prop
    · filter_upwards with h
      change ‖u h * Real.exp (-eta * u h) * Real.exp _‖ ≤ _
      simp only [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      apply le_trans _ (hbound (1+eta) h (by positivity))
      apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
      calc |u h| * Real.exp (-eta * u h) ≤ Real.exp |u h| * Real.exp (-eta * u h) := by
             apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _); linarith [Real.add_one_le_exp |u h|]
           _ ≤ _ := by rw [← Real.exp_add]; apply Real.exp_le_exp.mpr; linarith [hneg h]
  have hi : (∫ h, num h) ≤ (1/eta) * Real.sqrt (Real.pi / (lam/2)) := by
    rw [← integral_gaussian, ← integral_const_mul]
    apply integral_mono ni ((integrable_exp_neg_mul_sq (by positivity)).const_mul _)
    intro h
    apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
    rw [show -eta * u h = -(eta*u h) by ring, Real.exp_neg, ← div_eq_mul_inv]
    apply (div_le_div_iff₀ (Real.exp_pos _) he).mpr
    linarith [Real.add_one_le_exp (eta*u h)]
  have dlo : Real.exp (-(K eta)) * Real.sqrt (Real.pi / (3*lam/4)) ≤ ∫ h, den h := by
    rw [← integral_gaussian, ← integral_const_mul]
    apply integral_mono ((integrable_exp_neg_mul_sq (by positivity)).const_mul _) di
    intro h
    dsimp [den,w]; rw [← Real.exp_add, ← Real.exp_add]; apply Real.exp_le_exp.mpr
    have h1 := mul_le_mul_of_nonneg_left (le_abs_self (u h)) he.le
    linarith [hg eta h he.le]
  have hp : 0 < Real.exp (-(K eta)) * Real.sqrt (Real.pi / (3*lam/4)) := by positivity
  apply (div_le_div_iff₀ (hp.trans_le dlo) hp).mpr
  exact (mul_le_mul_of_nonneg_right hi hp.le).trans (mul_le_mul_of_nonneg_left dlo (by positivity))
