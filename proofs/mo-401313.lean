import OMAStatements.S_mo_401313

open Matrix Metric
open scoped BigOperators

namespace UnitarySum

variable {n : ℕ}

private lemma unitary_norm_eq (U : Matrix (Fin n) (Fin n) ℂ)
    (hU : U ∈ unitaryGroup (Fin n) ℂ) (v : EuclideanSpace ℂ (Fin n)) :
    ‖(toEuclideanCLM (𝕜 := ℂ) (n := Fin n)) U v‖ = ‖v‖ := by
  apply ContinuousLinearMap.norm_map_of_mem_unitary
  exact Unitary.map_mem (toEuclideanCLM (𝕜 := ℂ) (n := Fin n)) hU

private lemma modulus_bounds (U V : Matrix (Fin n) (Fin n) ℂ)
    (hU : U ∈ unitaryGroup (Fin n) ℂ) (hV : V ∈ unitaryGroup (Fin n) ℂ)
    (a b z : ℂ) (v : EuclideanSpace ℂ (Fin n)) (hv : v ≠ 0)
    (he : (toEuclideanCLM (𝕜 := ℂ) (n := Fin n)) (a • U + b • V) v = z • v) :
    |‖a‖ - ‖b‖| ≤ ‖z‖ ∧ ‖z‖ ≤ ‖a‖ + ‖b‖ := by
  simp only [map_add, map_smul, _root_.add_apply, _root_.smul_apply] at he
  have h₁ := abs_norm_sub_norm_le (a • (toEuclideanCLM (𝕜 := ℂ) (n := Fin n)) U v) (-(b • (toEuclideanCLM (𝕜 := ℂ) (n := Fin n)) V v))
  rw [norm_neg, sub_neg_eq_add, he, norm_smul, norm_smul, norm_smul,
    unitary_norm_eq U hU, unitary_norm_eq V hV, ← sub_mul, abs_mul,
    abs_of_nonneg (norm_nonneg v)] at h₁
  have h₂ := norm_add_le (a • (toEuclideanCLM (𝕜 := ℂ) (n := Fin n)) U v) (b • (toEuclideanCLM (𝕜 := ℂ) (n := Fin n)) V v)
  rw [he, norm_smul, norm_smul, norm_smul, unitary_norm_eq U hU, unitary_norm_eq V hV,
    ← add_mul] at h₂
  exact ⟨le_of_mul_le_mul_right h₁ (norm_pos_iff.mpr hv),
    le_of_mul_le_mul_right h₂ (norm_pos_iff.mpr hv)⟩

private lemma annulus (U V : Matrix (Fin n) (Fin n) ℂ)
    (hU : U ∈ unitaryGroup (Fin n) ℂ) (hV : V ∈ unitaryGroup (Fin n) ℂ)
    (a b z : ℂ) (hd : (z • (1 : Matrix (Fin n) (Fin n) ℂ) - (a • U + b • V)).det = 0) :
    |‖a‖ - ‖b‖| ≤ ‖z‖ ∧ ‖z‖ ≤ ‖a‖ + ‖b‖ := by
  obtain ⟨x, hx, he⟩ := exists_mulVec_eq_zero_iff.mpr hd
  have hh :
      (toEuclideanCLM (𝕜 := ℂ) (n := Fin n)) (z • (1 : Matrix (Fin n) (Fin n) ℂ) - (a • U + b • V))
        (WithLp.toLp 2 x) = 0 := by
    rw [toEuclideanCLM_toLp, he]
    rfl
  simp only [map_sub, map_smul, map_one, _root_.sub_apply,
    _root_.smul_apply, one_apply_eq_self, sub_eq_zero] at hh
  exact modulus_bounds U V hU hV a b z _ (by simpa using hx) hh.symm

private lemma phase_det_ne_zero (U V : Matrix (Fin n) (Fin n) ℂ)
    (hU : U ∈ unitaryGroup (Fin n) ℂ) (hV : V ∈ unitaryGroup (Fin n) ℂ)
    (a b : ℂ) (ha : a ≠ 0) (hab : ‖b‖ ≤ ‖a‖) (z : ℂ) (hz : ‖z‖ < 1) :
    (a • U + (z * b) • V).det ≠ 0 := by
  intro hd
  obtain ⟨x, hx, he⟩ := exists_mulVec_eq_zero_iff.mpr hd
  have hh : (toEuclideanCLM (𝕜 := ℂ) (n := Fin n)) (a • U + (z * b) • V) (WithLp.toLp 2 x) = (0 : ℂ) • WithLp.toLp 2 x := by
    rw [toEuclideanCLM_toLp, he, zero_smul]
    rfl
  have h := (modulus_bounds U V hU hV a (z * b) 0 _ (by simpa using hx) hh).1
  have hα : 0 < ‖a‖ := norm_pos_iff.mpr ha
  have hβ : ‖z * b‖ < ‖a‖ := by
    rw [norm_mul]
    calc
      ‖z‖ * ‖b‖ ≤ ‖z‖ * ‖a‖ := mul_le_mul_of_nonneg_left hab (norm_nonneg z)
      _ < ‖a‖ := by simpa using mul_lt_mul_of_pos_right hz hα
  have hpos : 0 < |‖a‖ - ‖z * b‖| := abs_pos.mpr (sub_ne_zero.mpr hβ.ne.symm)
  exact (not_le.mpr hpos) (by simpa only [norm_zero] using h)

private lemma phase_det_analytic (U V : Matrix (Fin n) (Fin n) ℂ) (a b : ℂ) :
    AnalyticOnNhd ℂ (fun z : ℂ => (a • U + (z * b) • V).det) (Set.univ : Set ℂ) := by
  intro w _
  simp only [Matrix.det_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  apply Finset.analyticAt_fun_sum
  intro σ _
  simp only [Units.smul_def, zsmul_eq_mul]
  apply AnalyticAt.fun_mul analyticAt_const
  apply Finset.analyticAt_fun_prod
  intro i _
  fun_prop

private lemma det_norm_eq_one (U : Matrix (Fin n) (Fin n) ℂ)
    (hU : U ∈ unitaryGroup (Fin n) ℂ) : ‖U.det‖ = 1 :=
  CStarRing.norm_of_mem_unitary (Matrix.det_of_mem_unitary hU)

private lemma logdet_smul (U : Matrix (Fin n) (Fin n) ℂ)
    (hU : U ∈ unitaryGroup (Fin n) ℂ) (a : ℂ) :
    Real.log ‖(a • U).det‖ = (n : ℝ) * Real.log ‖a‖ := by
  simp [norm_pow, det_norm_eq_one U hU, Real.log_pow]

private lemma phase_mean (U V : Matrix (Fin n) (Fin n) ℂ)
    (hU : U ∈ unitaryGroup (Fin n) ℂ) (hV : V ∈ unitaryGroup (Fin n) ℂ)
    (a b : ℂ) (ha : a ≠ 0) (hab : ‖b‖ ≤ ‖a‖) :
    Real.circleAverage (fun z : ℂ => Real.log ‖(a • U + (z * b) • V).det‖) 0 1 =
      (n : ℝ) * Real.log ‖a‖ := by
  let f : ℂ → ℂ := fun z => (a • U + (z * b) • V).det
  have hanalytic : AnalyticOnNhd ℂ f (closedBall (0 : ℂ) |(1 : ℝ)|) :=
    (phase_det_analytic U V a b).mono (Set.subset_univ _)
  have hnz (z : ℂ) (hz : ‖z‖ < 1) : f z ≠ 0 := phase_det_ne_zero U V hU hV a b ha hab z hz
  change Real.circleAverage (Real.log ‖f ·‖) 0 1 = _
  rw [hanalytic.circleAverage_log_norm one_ne_zero (hnz 0 (by simp))]
  have hterm (z : ℂ) :
      (MeromorphicOn.divisor f (closedBall (0 : ℂ) |(1 : ℝ)|) z : ℝ) *
        Real.log ((1 : ℝ) * ‖(0 : ℂ) - z‖⁻¹) = 0 := by
    by_cases hball : z ∈ closedBall (0 : ℂ) |(1 : ℝ)|
    · have hz : ‖z‖ ≤ 1 := by simpa [mem_closedBall, dist_zero_right] using hball
      rcases hz.lt_or_eq with hz | hz
      · rw [MeromorphicOn.AnalyticOnNhd.divisor_apply hanalytic hball, (hanalytic z hball).analyticOrderAt_eq_zero.mpr
          (hnz z hz)]
        simp
      · simp [hz]
    · rw [Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ hball]
      simp
  simp only [hterm, finsum_zero, zero_add]
  simpa [f] using logdet_smul U hU a

private lemma phase_mean_lower (U W : Matrix (Fin n) (Fin n) ℂ)
    (hU : U ∈ unitaryGroup (Fin n) ℂ) (a : ℂ) (ha : a ≠ 0) :
    (n : ℝ) * Real.log ‖a‖ ≤
      Real.circleAverage (fun z : ℂ => Real.log ‖(a • U + z • W).det‖) 0 1 := by
  let f : ℂ → ℂ := fun z => (a • U + z • W).det
  have hanalytic : AnalyticOnNhd ℂ f (closedBall (0 : ℂ) |(1 : ℝ)|) := by
    simpa only [f, mul_one] using (phase_det_analytic U W a 1).mono
      (Set.subset_univ (closedBall (0 : ℂ) |(1 : ℝ)|))
  have hd : U.det ≠ 0 := norm_ne_zero_iff.mp (by simp [det_norm_eq_one U hU])
  have hf0 : f 0 ≠ 0 := by
    simpa [f, Matrix.det_smul] using mul_ne_zero (pow_ne_zero n ha) hd
  change _ ≤ Real.circleAverage (Real.log ‖f ·‖) 0 1
  rw [hanalytic.circleAverage_log_norm one_ne_zero hf0,
    show Real.log ‖f 0‖ = (n : ℝ) * Real.log ‖a‖ by simpa [f] using logdet_smul U hU a]
  apply le_add_of_nonneg_left
  apply finsum_nonneg
  intro z
  by_cases hball : z ∈ closedBall (0 : ℂ) |(1 : ℝ)|
  · apply mul_nonneg
    · exact_mod_cast MeromorphicOn.AnalyticOnNhd.divisor_nonneg hanalytic z
    by_cases hz : z = 0
    · simp [hz]
    have hzle : ‖z‖ ≤ 1 := by simpa [mem_closedBall, dist_zero_right] using hball
    simpa using Real.log_nonneg ((one_le_inv₀ (norm_pos_iff.mpr hz)).mpr hzle)
  · rw [Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ hball]
    simp

end UnitarySum

open UnitarySum in
theorem OMA.solution : type_of% @OMA.S_mo_401313.main := by
  intro n U V hU hV a b
  exact ⟨annulus U V hU hV a b, phase_mean U V hU hV a b,
    fun W => phase_mean_lower U W hU a⟩
