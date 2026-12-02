import OMAReductions.R_ERH_extended_riemann_hypothesis_R1_H2_R2_H2_R1

-- Credit: @Oceanswave

/-!
# Proof of `ERH.extended_riemann_hypothesis.R1.H2.R2.H2.R1.H1`

We prove the compactness uniform-margin and Archimedean resolution theorem for complex
polynomials on closed disks:
1. `Metric.closedBall (0 : ℂ) r` is compact (`isCompact_closedBall`), and the modulus
   `w ↦ ‖∑ j ∈ Finset.range l, a j * w ^ j‖` is continuous (`continuous_finsetSum`).
2. By the extreme value theorem (`IsCompact.exists_forall_le'`), there exists `t' > t` such
   that `t' ≤ ‖P w‖` for every `w` with `‖w‖ ≤ r`.
3. By the Archimedean property (`exists_nat_gt`), choose `D : ℕ` with `D > 2 * B / (t' - t)`,
   giving `0 < D` and `t + 2 * B / D < t' ≤ ‖P w‖` throughout the closed disk.
-/

theorem OMA.solution : OMA.R_ERH_extended_riemann_hypothesis_R1_H2_R2_H2_R1.H1 := by
  intro a l r t _ hgt
  let P : ℂ → ℂ := fun w => ∑ j ∈ Finset.range l, a j * w ^ j
  have hcont : Continuous (fun w : ℂ => ‖P w‖) :=
    (continuous_finsetSum (Finset.range l) fun j _ =>
      continuous_const.mul (continuous_pow j)).norm
  have hcomp : IsCompact (Metric.closedBall (0 : ℂ) r) := isCompact_closedBall (0 : ℂ) r
  have hgt' : ∀ w ∈ Metric.closedBall (0 : ℂ) r, t < ‖P w‖ := by
    intro w hw
    rw [Metric.mem_closedBall, dist_zero_right] at hw
    exact hgt w hw
  obtain ⟨t', htt', ht'le⟩ := hcomp.exists_forall_le' hcont.continuousOn hgt'
  let B : ℝ := ∑ j ∈ Finset.range l, ‖a j‖ * (j : ℝ)
  have hB : 0 ≤ B :=
    Finset.sum_nonneg fun j _ => mul_nonneg (norm_nonneg _) (Nat.cast_nonneg j)
  have hgap : 0 < t' - t := sub_pos.mpr htt'
  obtain ⟨D, hDlt⟩ := exists_nat_gt (2 * B / (t' - t))
  have hDpos : (0 : ℝ) < (D : ℝ) :=
    lt_of_le_of_lt (div_nonneg (mul_nonneg (by norm_num) hB) hgap.le) hDlt
  have hDnat : 0 < D := Nat.cast_pos.mp hDpos
  have hmargin : 2 * B / (D : ℝ) < t' - t := by
    have hmul : 2 * B < (D : ℝ) * (t' - t) := (div_lt_iff₀ hgap).mp hDlt
    exact (div_lt_iff₀ hDpos).mpr (by linarith)
  refine ⟨D, hDnat, fun w hw => ?_⟩
  have hmem : w ∈ Metric.closedBall (0 : ℂ) r := by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hw
  have hle : t' ≤ ‖P w‖ := ht'le w hmem
  linarith
