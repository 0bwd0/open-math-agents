import OMAStatements.S_mo_207516
import Mathlib
open OMA.S_mo_207516 Set MeasureTheory
open scoped Pointwise
private lemma fails {f : ℝ → ℝ} (h0 : f 0 = Real.sqrt 5) (h1 : f 1 = Real.sqrt 5)
    (hm : f (1/2) = 2) : ¬ ConcaveOn ℝ (Icc 0 1) f := by
  intro h
  have u := h.2 (show (0:ℝ) ∈ Icc 0 1 by constructor <;> norm_num) (show (1:ℝ) ∈ Icc 0 1 by constructor <;> norm_num) (show (0:ℝ) ≤ 1/2 by norm_num) (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)
  simp only [smul_eq_mul, mul_zero, mul_one, zero_add, h0, h1, hm] at u
  have v := Real.sqrt_lt_sqrt (by norm_num : (0:ℝ) ≤ 4) (by norm_num : (4:ℝ) < 5)
  norm_num at v
  linarith
private def box (x y : ℝ) : Set Plane := Icc 0 x ×ˢ Icc 0 y
private lemma box_body {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : Body (box x y) := by
  refine ⟨isCompact_Icc.prod isCompact_Icc, (convex_Icc _ _).prod (convex_Icc _ _), ?_⟩
  rw [box, interior_prod_eq, interior_Icc, interior_Icc]
  exact (nonempty_Ioo.mpr hx).prod (nonempty_Ioo.mpr hy)
private lemma box_area {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) : area (box x y) = x*y := by
  change (volume (Icc (0:ℝ) x ×ˢ Icc (0:ℝ) y)).toReal = _
  rw [Measure.volume_eq_prod ℝ ℝ, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc, sub_zero, sub_zero, ENNReal.toReal_mul, ENNReal.toReal_ofReal hx, ENNReal.toReal_ofReal hy]
private lemma box_add (x y z w : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hw : 0 ≤ w) : box x y + box z w = box (x+z) (y+w) := by
  simp only [box, Set.prod_add_prod_comm, Set.Icc_add_Icc hx hz, Set.Icc_add_Icc hy hw, zero_add]
private lemma scale_interval (a x : ℝ) (ha : 0 ≤ a) (hx : 0 ≤ x) : a • Icc (0:ℝ) x = Icc 0 (a*x) := by
  ext u
  constructor
  · rintro ⟨v,hv,rfl⟩
    exact ⟨mul_nonneg ha hv.1, mul_le_mul_of_nonneg_left hv.2 ha⟩
  · intro hu
    rcases ha.eq_or_lt with hh | hh
    · subst a
      have he : u = 0 := le_antisymm (by simpa using hu.2) hu.1
      exact ⟨0, ⟨le_rfl,hx⟩, by simp [he]⟩
    · exact ⟨u/a, ⟨div_nonneg hu.1 ha, (div_le_iff₀ hh).2 (by simpa [mul_comm] using hu.2)⟩, by change a * (u/a) = u; field_simp⟩
private lemma box_scale (a x y : ℝ) (ha : 0 ≤ a) (hx : 0 ≤ x) (hy : 0 ≤ y) : a • box x y = box (a*x) (a*y) := by
  simp only [box, Set.smul_set_prod, scale_interval a x ha hx, scale_interval a y ha hy]
private lemma box_mix (t x y z w : ℝ) (ht : 0 ≤ t) (ht' : 0 ≤ 1-t) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hw : 0 ≤ w) : interp t (box x y) (box z w) = box (t*x+(1-t)*z) (t*y+(1-t)*w) := by
  rw [interp, box_scale _ _ _ ht hx hy, box_scale _ _ _ ht' hz hw, box_add] <;> positivity
private lemma box_mixed (x y z w : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hw : 0 ≤ w) : mixedArea (box x y) (box z w) = ((x+z)*(y+w)-x*y-z*w)/2 := by
  rw [mixedArea, box_add _ _ _ _ hx hy hz hw, box_area (add_nonneg hx hz) (add_nonneg hy hw), box_area hx hy, box_area hz hw]
theorem OMA.solution : type_of% @OMA.S_mo_207516.main := by
  constructor
  · let A : Mat := Matrix.diagonal ![1,3]
    let B : Mat := Matrix.diagonal ![3,1]
    have hA : A.PosDef := Matrix.PosDef.diagonal (by intro i; fin_cases i <;> norm_num)
    have hB : B.PosDef := Matrix.PosDef.diagonal (by intro i; fin_cases i <;> norm_num)
    refine ⟨A,B,B,A,hA,hB,hB,hA, fails ?_ ?_ ?_⟩ <;> norm_num [A,B,disc,mix,Matrix.det_fin_two, Matrix.add_apply, Matrix.smul_apply, Matrix.diagonal]
  · refine ⟨box 1 3, box 3 1, box 3 1, box 1 3, box_body (by norm_num) (by norm_num), box_body (by norm_num) (by norm_num), box_body (by norm_num) (by norm_num), box_body (by norm_num) (by norm_num), fails ?_ ?_ ?_⟩ <;> norm_num [box_mix, box_mixed]
