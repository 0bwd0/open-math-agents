import OMAStatements.S_mo_386490
import Mathlib
open MeasureTheory OMA.S_mo_386490
open scoped ENNReal
private def clip (x : ℝ) := min (dist x 0) 1
private theorem clip_bound (x y : ℝ) : |clip x - clip y| ≤ dist x y ^ (1 / (2 : ℝ)) := by
  rw [← Real.sqrt_eq_rpow]
  have hx : 0 ≤ clip x := le_min dist_nonneg zero_le_one
  have hy : 0 ≤ clip y := le_min dist_nonneg zero_le_one
  have hx' : clip x ≤ 1 := min_le_right _ _
  have hy' : clip y ≤ 1 := min_le_right _ _
  have hd : |clip x - clip y| ≤ dist x y := by
    unfold clip
    have h₁ := dist_triangle x y 0
    have h₂ := dist_triangle y x 0
    rw [dist_comm y x] at h₂
    rw [abs_le]
    constructor <;> grind [dist_nonneg (x := x) (y := y)]
  have h1 : |clip x - clip y| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hs := Real.sq_sqrt (dist_nonneg (x := x) (y := y))
  nlinarith [mul_nonneg (abs_nonneg (clip x - clip y)) (sub_nonneg.mpr h1), Real.sqrt_nonneg (dist x y)]
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_386490.main) := by
  intro h
  let a : ℝ := 1/2
  have H := h ℝ 2 (by norm_num) (Measure.dirac a) (Measure.dirac 0) ⟨0, integrable_dirac (by finiteness), integrable_dirac (by finiteness)⟩
  let f : {f : ℝ → ℝ // ∀ x y, |f x - f y| ≤ dist x y ^ (1 / (2 : ℝ))} := ⟨clip, clip_bound⟩
  let γ : {γ : Measure (ℝ × ℝ) // γ.map Prod.fst = Measure.dirac a ∧ γ.map Prod.snd = Measure.dirac 0} := ⟨Measure.dirac (a, 0), by simp⟩
  have H' := (le_iSup (fun g : {g : ℝ → ℝ // ∀ x y, |g x - g y| ≤ dist x y ^ (1 / (2 : ℝ))} => ENNReal.ofReal ((∫ x, g.val x ∂Measure.dirac a) - (∫ x, g.val x ∂Measure.dirac 0))) f).trans (H.trans (iInf_le _ γ))
  norm_num [f, γ, clip, a, Real.dist_eq, Real.rpow_two, lintegral_dirac, ENNReal.ofReal_le_ofReal_iff] at H'
