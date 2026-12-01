import OMAStatements.S_mo_227711
import Mathlib
open MeasureTheory Set OMA.S_mo_227711
private lemma imgvol {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (a b : V n) (w : ℝ) (hw : 0 ≤ w) (he : ∀ i, b i - a i = w) : volume.real (M.mulVec '' box a b) = |M.det| * w^n := by
  change (volume (M.toLin' '' box a b)).toReal = _
  rw [Measure.addHaar_image_linearMap, LinearMap.det_toLin', ENNReal.toReal_mul]
  simp [box, Real.volume_pi_Ico, he, hw, ENNReal.toReal_pow]
private lemma imgmeas {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (h : M.det ≠ 0) (a b : V n) : MeasurableSet (M.mulVec '' box a b) := by
  let e := Matrix.toLin'OfInv (Matrix.nonsing_inv_mul M (isUnit_iff_ne_zero.mpr h)) (Matrix.mul_nonsing_inv M (isUnit_iff_ne_zero.mpr h))
  exact e.toContinuousLinearEquiv.toHomeomorph.measurableEmbedding.measurableSet_image' (MeasurableSet.univ_pi fun _ => measurableSet_Ico)
theorem OMA.solution : type_of% @OMA.S_mo_227711.main := by
  classical
  intro n hn M _ hm
  have hinj : Function.Injective (output M) := by
    intro b c eq
    have hv : vertex b = vertex c := Matrix.mulVec_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det M).mpr (isUnit_iff_ne_zero.mpr hm)) eq
    funext i
    have hi := congrFun hv i
    cases hb : b i <;> cases hc : c i <;> first | rfl | norm_num [vertex, hb, hc] at hi
  have pm (b : Signs n) : mass M (output M b) = (2^n : ℝ)⁻¹ := by simp [mass, hinj.eq_iff, Finset.filter_eq']
  have lg : Real.logb 2 (2^n) = (n : ℝ) := by rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
  have hd : discreteH M = n := by
    simp [discreteH, pm, Real.logb_inv, lg, Signs] <;> field_simp
  refine ⟨hd, fun b => ?_⟩
  have vc : volume.real (cell M b) = |M.det| * 2^n := imgvol M (fun i => vertex b i - 1) (fun i => vertex b i + 1) 2 (by norm_num) (fun i => by ring)
  have vr : volume.real (region M) = |M.det| * 4^n := imgvol M (fun _ => -2) (fun _ => 2) 4 (by norm_num) (by intros; norm_num)
  have sub : cell M b ⊆ region M := by
    apply image_mono
    intro x hx i hi
    obtain ⟨hl, hu⟩ := hx i hi
    change -2 ≤ x i ∧ x i < 2
    cases hb : b i <;> norm_num [vertex, hb] at hl hu <;> constructor <;> linarith
  have mr : MeasurableSet (region M) := imgmeas M hm _ _
  have mc : MeasurableSet (cell M b) := imgmeas M hm _ _
  have nz : |M.det| ≠ 0 := abs_ne_zero.mpr hm
  have p4 : (4:ℝ)^n = 2^n * 2^n := by rw [← mul_pow]; norm_num
  refine ⟨vc, ?_, ?_⟩
  · rw [setIntegral_congr_fun mc (f := density M) (g := fun _ => (volume.real (region M))⁻¹) (fun x hx => indicator_of_mem (sub hx) _), setIntegral_const, smul_eq_mul, vc, vr, pm, p4]
    field_simp
  · have form : (fun x => density M x * Real.logb 2 (density M x)) = (region M).indicator (fun _ => (volume.real (region M))⁻¹ * Real.logb 2 ((volume.real (region M))⁻¹)) := by
      funext x
      by_cases hx : x ∈ region M <;> simp [density, hx]
    rw [diffH, form, integral_indicator mr, setIntegral_const, smul_eq_mul, vc, vr, hd, Real.logb_inv]
    have h4 : |M.det| * 4^n ≠ 0 := mul_ne_zero nz (by positivity)
    rw [← mul_assoc, mul_inv_cancel₀ h4, one_mul, neg_neg, p4, ← mul_assoc, Real.logb_mul (mul_ne_zero nz (by positivity)) (by positivity), lg]
    ring
