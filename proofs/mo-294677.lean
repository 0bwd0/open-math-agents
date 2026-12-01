import OMAStatements.S_mo_294677
import Mathlib
open OMA.S_mo_294677
private def u (t : ℝ) : G := ⟨!![1,t,0; 0,1,0; 0,0,1], by simp [Matrix.det_fin_three]⟩
private noncomputable def diag (t : ℝ) (ht : t ≠ 0) : G := ⟨!![t,0,0; 0,1,0; 0,0,t⁻¹], by simp [Matrix.det_fin_three, ht]⟩
private theorem intertwine (t : ℝ) (ht : t ≠ 0) : u t * diag t ht = diag t ht * u 1 := by
  apply Matrix.SpecialLinearGroup.ext
  intro i j
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul]
  fin_cases i <;> fin_cases j <;> simp [u, diag, Matrix.mul_apply, Fin.sum_univ_three]
private theorem u_zero : u 0 = 1 := by
  apply Matrix.SpecialLinearGroup.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [u, Matrix.one_apply]
private theorem u_ne : u 1 ≠ 1 := by
  intro h
  have he := congrArg (fun x : G => x.val 0 1) h
  norm_num [u, Matrix.one_apply] at he

theorem OMA.solution : type_of% @OMA.S_mo_294677.main := by
  letI : TopologicalSpace G := TopologicalSpace.induced (fun x : G => x.val) inferInstance
  intro m hc hL
  have hu : Continuous u := by
    apply continuous_induced_rng.mpr
    apply continuous_matrix
    intro i j
    fin_cases i <;> fin_cases j <;> first | exact continuous_const | exact continuous_id
  have hcont := hc.comp hu
  letI : MetricSpace G := m
  constructor
  · intro x y
    have h := hL x y 1
    rw [mul_one] at h
    have h₁ := dist_triangle (x*y) x y
    have h₂ := dist_triangle x (1:G) y
    rw [dist_comm (1:G) y] at h₂
    change dist (x*y) x = dist y 1 at h
    change dist (x*y) y ≤ dist x 1 + 2 * dist y 1
    linarith
  · rintro ⟨C,hC,h⟩
    let r := dist (u 1) (1:G)
    have hr : 0 < r := dist_pos.mpr u_ne
    let ε := r / C
    have hε : 0 < ε := div_pos hr hC
    have he : ∀ᶠ t : ℝ in nhds 0, dist (u t) 1 < ε := by
      apply hcont.continuousAt.eventually_lt continuousAt_const
      simpa [Function.comp_def,u_zero] using hε
    obtain ⟨δ,hδ,hball⟩ := Metric.eventually_nhds_iff.mp he
    let t := δ / 2
    have ht : 0 < t := by dsimp [t]; linarith
    have hsmall := hball (y := t) (by rw [Real.dist_eq,sub_zero,abs_of_pos ht]; dsimp [t]; linarith)
    let y := diag t ht.ne'
    have hb := h ε hε (u t) y hsmall
    have hw : u t * y = y * u 1 := intertwine t ht.ne'
    rw [hw] at hb
    have hl := hL y (u 1) 1
    simp only [mul_one] at hl
    rw [hl] at hb
    change r < C * (r / C) at hb
    have hcancel : C * (r / C) = r := by field_simp [hC.ne']
    rw [hcancel] at hb
    exact lt_irrefl r hb
