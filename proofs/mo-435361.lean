import OMAStatements.S_mo_435361
import Mathlib

open Real MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_435361.main := by
  intro C hC hb p hp
  have hK := hb.isCompact_closure
  have hint : ∀ F : ℝ × ℝ → ℝ, Continuous F → IntegrableOn F C volume := fun F hF =>
    (hF.continuousOn.integrableOn_compact hK).mono_set subset_closure
  set A := ∫ x in C, ((x.2 - p.2) ^ 2 - (x.1 - p.1) ^ 2) with hA
  set B := ∫ x in C, 2 * (x.2 - p.2) * (x.1 - p.1) with hB
  have hcont : Continuous (fun φ : ℝ => A * cos φ - B * sin φ) := by fun_prop
  have h0 : (0 : ℝ) ∈ Set.uIcc (A * cos 0 - B * sin 0) (A * cos π - B * sin π) := by
    simp only [cos_zero, sin_zero, cos_pi, sin_pi]
    rcases le_total 0 A with h | h
    · rw [Set.mem_uIcc]; right; constructor <;> linarith
    · rw [Set.mem_uIcc]; left; constructor <;> linarith
  obtain ⟨φ, -, hφ⟩ := intermediate_value_uIcc hcont.continuousOn h0
  refine ⟨φ / 2, ?_⟩
  have hcφ : cos φ = cos (φ / 2) ^ 2 - sin (φ / 2) ^ 2 := by
    rw [← cos_two_mul']; ring_nf
  have hsφ : sin φ = 2 * sin (φ / 2) * cos (φ / 2) := by
    rw [← sin_two_mul]; ring_nf
  rw [← sub_eq_zero, ← integral_sub (hint _ (by fun_prop)) (hint _ (by fun_prop))]
  have hpt : ∀ x : ℝ × ℝ, ((x.2 - p.2) * cos (φ / 2) - (x.1 - p.1) * sin (φ / 2)) ^ 2 -
      ((x.2 - p.2) * cos (φ / 2 + π / 2) - (x.1 - p.1) * sin (φ / 2 + π / 2)) ^ 2 =
      cos φ * ((x.2 - p.2) ^ 2 - (x.1 - p.1) ^ 2) - sin φ * (2 * (x.2 - p.2) * (x.1 - p.1)) := by
    intro x
    rw [cos_add_pi_div_two, sin_add_pi_div_two, hcφ, hsφ]
    ring
  simp_rw [hpt]
  rw [integral_sub ((hint _ (by fun_prop)).const_mul _) ((hint _ (by fun_prop)).const_mul _),
    integral_const_mul, integral_const_mul, ← hA, ← hB]
  linarith
