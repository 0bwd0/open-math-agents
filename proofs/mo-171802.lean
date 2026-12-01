import OMAStatements.S_mo_171802
import Mathlib
open Filter Topology

theorem OMA.solution : type_of% @OMA.S_mo_171802.main := by
  classical
  intro 𝕜 X Y _ _ _ _ _ _ _ _ ⟨C, hC, h⟩ T
  obtain ⟨d, hd⟩ := TopologicalSpace.exists_dense_seq Y
  choose P hr hb ha using fun n : ℕ => h ((Finset.range (n+1)).image d) (1 / ((n : ℝ) + 1)) (by positivity)
  refine ⟨fun n => (P n).comp T, C * ‖T‖, ?_, ?_, ?_⟩
  · intro n
    letI := hr n
    have incl := LinearMap.range_comp_le_range T.toLinearMap (P n).toLinearMap
    exact FiniteDimensional.of_injective (Submodule.inclusion incl) (Submodule.inclusion_injective incl)
  · intro n
    exact ((P n).opNorm_comp_le T).trans (mul_le_mul_of_nonneg_right (hb n) (norm_nonneg T))
  · intro x
    apply Metric.tendsto_atTop.mpr
    intro ε hε
    obtain ⟨k, hk⟩ := Metric.denseRange_iff.mp hd (T x) (ε / (2 * (C + 1))) (by positivity)
    obtain ⟨N, hN⟩ := exists_nat_gt (2 / ε)
    refine ⟨max N k, fun n hn => ?_⟩
    have hkn : k ≤ n := (le_max_right _ _).trans hn
    have hNn : (N : ℝ) ≤ n := by exact_mod_cast (le_max_left N k).trans hn
    have hnε : 1 / ((n : ℝ) + 1) < ε / 2 := by
      apply (div_lt_iff₀ (by positivity : 0 < (n : ℝ) + 1)).2
      have := (div_lt_iff₀ hε).1 hN
      nlinarith [mul_le_mul_of_nonneg_right hNn hε.le]
    have he := ha n (d k) (Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr (by omega), rfl⟩)
    have hl : dist (P n (T x)) (P n (d k)) ≤ C * dist (T x) (d k) := by
      rw [dist_eq_norm, dist_eq_norm, ← map_sub]
      exact ((P n).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hb n) (norm_nonneg _))
    change dist (P n (T x)) (T x) < ε
    have hsmall := (lt_div_iff₀ (by positivity : 0 < 2 * (C + 1))).1 hk
    have h₁ := dist_triangle (P n (T x)) (P n (d k)) (T x)
    have h₂ := dist_triangle (P n (d k)) (d k) (T x)
    rw [dist_comm (d k) (T x)] at h₂
    nlinarith
