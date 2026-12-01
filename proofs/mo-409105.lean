import OMAStatements.S_mo_409105

open OMA.S_mo_409105

theorem OMA.solution : type_of% @OMA.S_mo_409105.main := by
  ext y
  simp only [Set.mem_ofPred_eq, Metric.mem_closedBall]
  constructor
  · intro hy
    refine hy 0 1 ?_
    intro a ha
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one,
      Fin.forall_fin_two]
    simp only [Real.norm_eq_abs]
    rw [Set.mem_ofPred_eq] at ha
    constructor <;> linarith [abs_nonneg (a 0), abs_nonneg (a 1)]
  · intro hy x r hsub
    have hr : 0 ≤ r := by
      have h0 : (0 : Fin 2 → ℝ) ∈ Metric.closedBall x r :=
        hsub (by simp)
      exact le_trans dist_nonneg (Metric.mem_closedBall.mp h0)
    rw [dist_eq_norm, pi_norm_le_iff_of_nonneg hr, Fin.forall_fin_two]
    have hy' : |y 0| ≤ 1 ∧ |y 1| ≤ 1 := by
      have h := (pi_norm_le_iff_of_nonneg zero_le_one).mp (by simpa [dist_zero_right] using hy)
      rw [Fin.forall_fin_two] at h
      simpa [Real.norm_eq_abs] using h
    have hmem (v : Fin 2 → ℝ) (hv : |v 0| + |v 1| ≤ 1) :
        |v 0 - x 0| ≤ r ∧ |v 1 - x 1| ≤ r := by
      have hball : v ∈ Metric.closedBall x r := hsub hv
      rw [Metric.mem_closedBall, dist_eq_norm, pi_norm_le_iff_of_nonneg hr,
        Fin.forall_fin_two] at hball
      simpa [Real.norm_eq_abs] using hball
    simp only [Pi.sub_apply, Real.norm_eq_abs, abs_le]
    have hy0 := abs_le.mp hy'.1
    have hy1 := abs_le.mp hy'.2
    have h10 := (hmem ![1, 0] (by norm_num)).1
    have hm10 := (hmem ![-1, 0] (by norm_num)).1
    have h01 := (hmem ![0, 1] (by norm_num)).2
    have h0m1 := (hmem ![0, -1] (by norm_num)).2
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      abs_le] at h10 hm10 h01 h0m1
    refine ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
