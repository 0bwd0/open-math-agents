import OMAStatements.S_mo_338869
import Mathlib

open OMA.S_mo_338869 MeasureTheory Set Matrix

private noncomputable def mat (b : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![0, b; -(4*b)⁻¹, 0]

private theorem spec (b : ℝ) (hb : 0 < b) (z : ℂ) (hz : ((mat b).charpoly.map Complex.ofRealHom).IsRoot z) : z.im ≠ 0 ∧ ‖z‖ < 1 := by
  have he : z * z + 1/4 = 0 := by
    rw [← Matrix.charpoly_map] at hz
    simpa [Polynomial.IsRoot, Matrix.charpoly, Matrix.charmatrix, Matrix.det_fin_two, Matrix.map_apply, mat, Matrix.diagonal_apply, hb.ne', mul_comm, mul_left_comm, mul_assoc] using hz
  have h₁ := congrArg Complex.re he
  have h₂ := congrArg Complex.im he
  norm_num [Complex.mul_re, Complex.mul_im] at h₁ h₂
  have hn : z.im ≠ 0 := by intro h; rw [h] at h₁; nlinarith [sq_nonneg z.re]
  have hr : z.re = 0 := by rcases mul_eq_zero.mp (show z.re * z.im = 0 by linarith) with h|h; exact h; contradiction
  refine ⟨hn, ?_⟩
  have hs := Complex.sq_norm z
  rw [Complex.normSq_apply] at hs
  nlinarith [sq_nonneg (‖z‖ - 1), norm_nonneg z, show z.re * z.re = 0 by rw [hr]; ring]

private def bad (R : ℝ) (n : ℕ) : Set ℝ := Icc 0 (2 * Real.pi) ∩ {t | |Real.sin t| ≤ R / (n+1)}

private theorem vanish (R : ℝ) (hR : 0 < R) : Filter.Tendsto (fun n => volume (bad R n)) Filter.atTop (nhds 0) := by
  have hm (n : ℕ) : MeasurableSet (bad R n) := measurableSet_Icc.inter (measurableSet_le (Real.continuous_sin.abs.measurable) measurable_const)
  have ha : Antitone (bad R) := by
    intro m n h t ht
    exact ⟨ht.1, ht.2.trans (div_le_div_of_nonneg_left hR.le (by positivity) (by exact_mod_cast Nat.succ_le_succ h))⟩
  have hi : (⋂ n, bad R n) ⊆ {t | Real.sin t = 0} := by
    intro t ht
    by_contra hn
    have hp : 0 < |Real.sin t| := abs_pos.mpr hn
    obtain ⟨n, hn'⟩ := exists_nat_gt (R / |Real.sin t|)
    have h := (mem_iInter.mp ht n).2
    have := (le_div_iff₀ (by positivity : (0:ℝ) < n+1)).mp h
    have := (div_lt_iff₀ hp).mp hn'
    nlinarith
  have hz : volume (⋂ n, bad R n) = 0 := by
    apply measure_mono_null hi
    apply Set.Countable.measure_zero
    apply (Set.countable_range (fun k : ℤ => (k:ℝ) * Real.pi)).mono
    intro t ht
    obtain ⟨k,hk⟩ := Real.sin_eq_zero_iff.mp ht
    exact ⟨k,hk⟩
  rw [← hz]
  apply tendsto_measure_iInter_atTop (fun n => (hm n).nullMeasurableSet) ha
  exact ⟨0, measure_inter_ne_top_of_left_ne_top (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)⟩

theorem OMA.solution : type_of% @OMA.S_mo_338869.main := by
  intro ε R hε hR
  have hp : 0 < ENNReal.ofReal (ε * (2 * Real.pi)) := ENNReal.ofReal_pos.mpr (by positivity)
  obtain ⟨n, hn⟩ := ((vanish R hR).eventually (gt_mem_nhds hp)).exists
  have hb : (0:ℝ) < n+1 := by positivity
  refine ⟨mat (n+1), spec _ hb, lt_of_le_of_lt (measure_mono ?_) hn⟩
  intro t ht
  refine ⟨ht.1, (le_div_iff₀ hb).mpr ?_⟩
  have hh := ht.2
  simp [lengthSq, Matrix.mulVec, dotProduct, Fin.sum_univ_two, circleVec, mat] at hh
  have hh' : |((n:ℝ)+1) * Real.sin t| ≤ R := by
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg ((4*((n:ℝ)+1))⁻¹ * Real.cos t)]
  rwa [abs_mul, abs_of_pos hb, mul_comm] at hh'
