import OMAStatements.S_mo_504633
import Mathlib
open Set Filter MeasureTheory Metric
open scoped Pointwise Topology

theorem OMA.solution : type_of% @OMA.S_mo_504633.main := by
  intro n K hK _ hne
  let E := EuclideanSpace ℝ (Fin (n+1))
  obtain ⟨a, ha⟩ := hne
  have haK := interior_subset ha
  obtain ⟨R, hR, hKR⟩ := hK.isBounded.subset_closedBall_lt 0 (0 : E)
  let v := volume.real (closedBall (0 : E) 1)
  have ballvol (b : E) (s : ℝ) (hs : 0 ≤ s) : volume.real (closedBall b s) = s^(n+1) * v := by
    dsimp only [v, Measure.real]
    rw [EuclideanSpace.volume_closedBall (Fin (n+1)) b s, EuclideanSpace.volume_closedBall (Fin (n+1)) 0 1]
    simp [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hs]
  have hlim : Tendsto (fun r : ℝ => volume.real (K + closedBall 0 r) / r^(n+1)) atTop (𝓝 v) := by
    have hratio : Tendsto (fun r : ℝ => 1 + R / r) atTop (𝓝 (1 + 0)) := tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_id)
    have hu := (hratio.pow (n+1)).mul (tendsto_const_nhds (x := v))
    simp only [add_zero, one_pow, one_mul] at hu
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
      have incl : closedBall a r ⊆ K + closedBall 0 r := by
        intro x hx
        refine ⟨a, haK, x-a, ?_, by abel⟩
        simpa [mem_closedBall, dist_eq_norm] using hx
      have h := measureReal_mono (μ := volume) incl ((hK.add (isCompact_closedBall _ _)).measure_lt_top.ne)
      rw [ballvol a r hr.le, mul_comm] at h
      exact (le_div_iff₀ (pow_pos hr _)).2 h
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
      have incl : K + closedBall 0 r ⊆ closedBall (0 : E) (R+r) := by
        intro x hx
        obtain ⟨y, hy, z, hz, rfl⟩ := hx
        have hy' := hKR hy
        simp only [mem_closedBall, dist_zero_right] at hy' hz ⊢
        exact (norm_add_le _ _).trans (add_le_add hy' hz)
      have h := measureReal_mono (μ := volume) incl (isCompact_closedBall _ _).measure_lt_top.ne
      rw [ballvol _ _ (add_nonneg hR.le hr.le)] at h
      apply (div_le_iff₀ (pow_pos hr _)).2
      calc
        _ ≤ (R+r)^(n+1) * v := h
        _ = (1+R/r)^(n+1) * v * r^(n+1) := by
          rw [mul_right_comm, ← mul_pow, add_mul, one_mul, div_mul_cancel₀ _ hr.ne', add_comm]
  have hp : Tendsto (fun r : ℝ => r^(n+1)) atTop atTop := by
    simpa using (tendsto_pow_div_pow_atTop_atTop (𝕜 := ℝ) (p := n+1) (q := 0) (by omega))
  have hzero : Tendsto (fun r : ℝ => volume.real K / r^(n+1)) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hp
  simpa only [sub_zero, sub_div] using hlim.sub hzero
