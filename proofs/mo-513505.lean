import OMAStatements.S_mo_513505
import Mathlib

open OMA.S_mo_513505

theorem OMA.solution : type_of% @OMA.S_mo_513505.main := by
  intro l u C r _ _ _ _ h x hx y hy a b ha hb hab
  obtain ⟨s, hs, hxs⟩ := hx
  obtain ⟨t, ht, hyt⟩ := hy
  have hm := (convex_Icc l u : Convex ℝ (Set.Icc l u)) hs ht ha hb hab
  refine ⟨a*s+b*t, hm, ?_⟩
  rw [Metric.mem_closedBall, dist_eq_norm] at hxs hyt ⊢
  let m := a*s+b*t
  have he : a • x + b • y - C m = (a • (x-C s) + b • (y-C t)) + (a • C s + b • C t - C m) := by
    simp only [smul_sub]; abel
  change ‖a • x + b • y - C m‖ ≤ r m
  rw [he]
  have h1 := norm_add_le (a • (x-C s)) (b • (y-C t))
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg ha, abs_of_nonneg hb] at h1
  have h2 := norm_add_le (a • (x-C s) + b • (y-C t)) (a • C s + b • C t - C m)
  have h3 := h s hs t ht a b ha hb hab
  change ‖a • C s + b • C t - C m‖ + (a*r s+b*r t) ≤ r m at h3
  linarith [mul_le_mul_of_nonneg_left hxs ha, mul_le_mul_of_nonneg_left hyt hb]
