import OMAStatements.S_mo_468782

open scoped ContDiff NNReal

namespace OMA.P_mo_468782

open MeasureTheory Set OMA.S_mo_468782
open scoped Topology

private theorem cell_bound {K : Type*} [RCLike K] {l r : ℝ} (hlr : l ≤ r)
    {g f : ℝ → K} (hg : IntervalIntegrable g volume l r) (hf : ContinuousOn f (Icc l r))
    {M : ℝ≥0} (hM : LipschitzOnWith M f (Icc l r)) :
    ‖(∫ x in l..r, g x * f x) - (∫ x in l..r, g x) * f r‖ ≤
      ((M : ℝ) * (r-l)) * ∫ x in l..r, ‖g x‖ := by
  have hc := hg.mul_continuousOn (f := g) (by simpa [uIcc_of_le hlr] using hf)
  have hd : IntervalIntegrable (fun x => g x * (f x - f r)) volume l r :=
    hg.mul_continuousOn (by simpa [uIcc_of_le hlr, Pi.sub_def] using hf.sub (continuousOn_const (c := f r)))
  rw [← intervalIntegral.integral_mul_const, ← intervalIntegral.integral_sub hc (hg.mul_const _)]
  simp_rw [← mul_sub]
  refine (intervalIntegral.norm_integral_le_integral_norm hlr).trans ?_
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_on hlr hd.norm (hg.norm.const_mul _)
  intro x hx
  have hfr := hM.dist_le_mul x hx r (right_mem_Icc.mpr hlr)
  rw [dist_eq_norm, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hx.2)] at hfr
  rw [norm_mul, mul_comm (‖g x‖)]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  exact hfr.trans (mul_le_mul_of_nonneg_left (by linarith [hx.1]) M.coe_nonneg)

private theorem quadrature {K : Type*} [RCLike K] {a : ℝ} {N : ℕ} (ha : 0 < a)
    {g f : ℝ → K} (hg : IntervalIntegrable g volume 0 (node a N))
    (hf : ContinuousOn f (Icc 0 (node a N))) {M : ℝ≥0}
    (hM : LipschitzOnWith M f (Icc 0 (node a N))) :
    ‖value (node a N) g f - estimate a N g f‖ ≤
      (M : ℝ) * a * ∫ x in 0..node a N, ‖g x‖ := by
  have mon : Monotone (node a) := fun i j hij => mul_le_mul_of_nonneg_left (by exact_mod_cast hij) ha.le
  have z : node a 0 = 0 := by simp [node]
  have pos : 0 ≤ node a N := z ▸ mon (Nat.zero_le N)
  have inc (j : ℕ) : node a j ≤ node a (j+1) := mon (Nat.le_succ _)
  have sub (j : ℕ) (hj : j < N) : Icc (node a j) (node a (j+1)) ⊆ Icc 0 (node a N) :=
    Icc_subset_Icc (z ▸ mon (Nat.zero_le j)) (mon hj)
  have ig (j : ℕ) (hj : j < N) : IntervalIntegrable g volume (node a j) (node a (j+1)) :=
    hg.mono_set (by simpa [uIcc_of_le (inc j), uIcc_of_le pos] using sub j hj)
  have ip (j : ℕ) (hj : j < N) : IntervalIntegrable (fun x => g x * f x) volume (node a j) (node a (j+1)) :=
    (ig j hj).mul_continuousOn (by simpa [uIcc_of_le (inc j)] using hf.mono (sub j hj))
  unfold value estimate
  rw [← z, ← intervalIntegral.sum_integral_adjacent_intervals ip,
    ← intervalIntegral.sum_integral_adjacent_intervals (fun j hj => (ig j hj).norm),
    ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
  intro j hj
  have hj' := Finset.mem_range.mp hj
  have width : node a (j+1) - node a j = a := by simp [node, mul_add]
  simpa only [width] using cell_bound (inc j) (ig j hj') (hf.mono (sub j hj')) (hM.mono (sub j hj'))

private theorem undetectable {K : Type*} [RCLike K] {B : ℝ} (hB : 0 ≤ B)
    {g : ℝ → K} (hg : IntervalIntegrable g volume 0 B)
    (hn : ¬ (∀ᵐ x ∂volume.restrict (Ioc 0 B), g x = 0)) (s : Finset ℝ) :
    ∃ w : ℝ → K, ContDiff ℝ ∞ w ∧ (∀ t ∈ s, w t = 0) ∧ value B g w ≠ 0 := by
  classical
  let μ := volume.restrict (Ioc 0 B)
  by_contra! h
  have hvan : ∀ᵐ x ∂μ, x ∈ ((s : Set ℝ)ᶜ) → g x = 0 := by
    apply s.finite_toSet.isClosed.isOpen_compl.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (hg.1.locallyIntegrable.locallyIntegrableOn _)
    intro φ hφ hcs hs
    let w : ℝ → K := fun x => (φ x : K)
    have hw : ContDiff ℝ ∞ w := (RCLike.ofRealCLM (K := K)).contDiff.comp hφ
    have hh := h w hw (fun t ht => by
      have hz : φ t = 0 := image_eq_zero_of_notMem_tsupport (fun ht' => hs ht' ht)
      simp [w, hz])
    simpa [value, intervalIntegral.integral_of_le hB, μ, w, RCLike.real_smul_eq_coe_mul, mul_comm] using hh
  apply hn
  filter_upwards [hvan, s.finite_toSet.countable.ae_notMem μ] with x hx hxs
  exact hx hxs

end OMA.P_mo_468782

open MeasureTheory Set OMA.S_mo_468782 OMA.P_mo_468782 in
theorem OMA.solution : type_of% @OMA.S_mo_468782.main := by
  intro K _ a N ha hN g hg f hf
  refine ⟨hf.exists_lipschitzOnWith (by simp) (convex_Icc _ _) isCompact_Icc,
    fun M hM => quadrature ha hg hf.continuousOn hM, ?_⟩
  intro hn v
  classical
  let B := node a N
  have hB : 0 ≤ B := mul_nonneg ha.le (Nat.cast_nonneg _)
  let s := (Finset.range N).image (fun j => node a (j+1))
  obtain ⟨w, hw, hz, hwv⟩ := undetectable hB hg hn s
  let c := (v - value B g f) / value B g w
  refine ⟨fun x => f x + c * w x, hf.add (contDiffOn_const.mul hw.contDiffOn), ?_, ?_⟩
  · intro j hj
    simp [hz _ (Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hj, rfl⟩)]
  · have hgf : IntervalIntegrable (fun x => g x * f x) volume 0 B := hg.mul_continuousOn (by rw [uIcc_of_le (show 0 ≤ node a N from hB)]; exact hf.continuousOn)
    have hgw := hg.mul_continuousOn hw.continuous.continuousOn
    change (∫ x in 0..B, g x * (f x + c * w x)) = v
    simp_rw [show ∀ x, g x * (f x + c*w x) = g x * f x + c * (g x * w x) from fun x => by ring]
    rw [intervalIntegral.integral_add hgf (hgw.const_mul c), intervalIntegral.integral_const_mul]
    change value B g f + c * value B g w = v
    dsimp [c]
    field_simp
    ring

