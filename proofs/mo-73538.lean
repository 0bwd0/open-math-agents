import OMAStatements.S_mo_73538
import Mathlib
open OMA.S_mo_73538

theorem OMA.solution : type_of% @OMA.S_mo_73538.main := by
  intro n basis c h
  have hc : ConvexOn ℝ Set.univ (fit basis c) := by
    refine ⟨convex_univ, ?_⟩
    intro x hx y hy a b ha hb hab
    let z : Point := a • x + b • y
    have cancel : a * (∑ i, slope basis c z i * (x i - z i)) + b * (∑ i, slope basis c z i * (y i - z i)) = 0 := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_eq_zero
      intro i hi
      have hz : z i = a * x i + b * y i := rfl
      linear_combination -(slope basis c z i) * hz - (slope basis c z i * z i) * hab
    have hsum := add_le_add (mul_le_mul_of_nonneg_left (h z x) ha) (mul_le_mul_of_nonneg_left (h z y) hb)
    change fit basis c z ≤ a * fit basis c x + b * fit basis c y
    linear_combination hsum - cancel - (fit basis c z) * hab
  refine ⟨hc, ?_⟩
  intro level x hx y hy a b ha hb hab
  change fit basis c (a • x + b • y) ≤ level
  calc
    _ ≤ a * fit basis c x + b * fit basis c y := hc.2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab
    _ ≤ a * level + b * level := add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)
    _ = level := by rw [← add_mul, hab, one_mul]
