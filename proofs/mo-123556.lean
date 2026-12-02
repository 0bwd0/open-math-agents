import OMAStatements.S_mo_123556
import Mathlib

namespace OMA.W255_123556

open MeasureTheory ProbabilityTheory OMA.S_mo_123556

lemma bary_apply {d N : ℕ} (X : Sample d N) (w : Fin N → ℝ) :
    barycenter X w = ∑ i : Fin N, w i • X i.succ := by
  simp [barycenter, LinearMap.sum_apply]

lemma hull_compact {d N : ℕ} (X : Sample d N) : IsCompact (hull X) :=
  (isCompact_stdSimplex ℝ (Fin N)).image (LinearMap.continuous_of_finiteDimensional _)

lemma hull_convex {d N : ℕ} (X : Sample d N) : Convex ℝ (hull X) :=
  (convex_stdSimplex ℝ (Fin N)).linear_image (barycenter X)

lemma mem_hull {d N : ℕ} (X : Sample d N) (i : Fin N) : X i.succ ∈ hull X := by
  refine ⟨Pi.single i 1, single_mem_stdSimplex ℝ i, ?_⟩
  rw [bary_apply]
  simp [Pi.single_apply]

lemma hull_nonempty {d N : ℕ} (hN : 0 < N) (X : Sample d N) : (hull X).Nonempty :=
  ⟨_, mem_hull X ⟨0, hN⟩⟩

lemma bary_dist {d N : ℕ} (X Y : Sample d N) (w : Fin N → ℝ) (hw : w ∈ stdSimplex ℝ (Fin N)) :
    dist (barycenter X w) (barycenter Y w) ≤ dist X Y := by
  rw [bary_apply, bary_apply, dist_eq_norm, ← Finset.sum_sub_distrib]
  calc ‖∑ i, (w i • X i.succ - w i • Y i.succ)‖ ≤ ∑ i, ‖w i • X i.succ - w i • Y i.succ‖ :=
        norm_sum_le _ _
    _ ≤ ∑ i, w i * dist X Y := by
        apply Finset.sum_le_sum
        intro i _
        rw [← smul_sub, norm_smul, Real.norm_of_nonneg (hw.1 i), ← dist_eq_norm]
        exact mul_le_mul_of_nonneg_left (dist_le_pi_dist X Y i.succ) (hw.1 i)
    _ = dist X Y := by rw [← Finset.sum_mul, hw.2, one_mul]

lemma hausdorff_le {d N : ℕ} (hN : 0 < N) (X Y : Sample d N) :
    Metric.hausdorffDist (hull X) (hull Y) ≤ dist X Y := by
  apply Metric.hausdorffDist_le_of_mem_dist dist_nonneg
  · rintro _ ⟨w, hw, rfl⟩
    exact ⟨_, ⟨w, hw, rfl⟩, bary_dist X Y w hw⟩
  · rintro _ ⟨w, hw, rfl⟩
    exact ⟨_, ⟨w, hw, rfl⟩, by rw [dist_comm X Y]; exact bary_dist Y X w hw⟩

lemma hd_le {d N : ℕ} (hN : 0 < N) (s : Vec d) (X Y : Sample d N) :
    hullDist X s ≤ hullDist Y s + 2 * dist X Y := by
  unfold hullDist
  have h1 := Metric.infDist_le_infDist_add_dist (x := X 0 + s) (y := Y 0 + s) (s := hull X)
  have h2 := Metric.infDist_le_infDist_add_hausdorffDist (x := Y 0 + s) (s := hull Y)
    (t := hull X) (Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded (hull_nonempty hN Y)
      (hull_nonempty hN X) (hull_compact Y).isBounded (hull_compact X).isBounded)
  have h3 := hausdorff_le hN Y X
  have h4 : dist (X 0 + s) (Y 0 + s) ≤ dist X Y := by
    rw [dist_add_right]; exact dist_le_pi_dist X Y 0
  rw [dist_comm Y X] at h3
  linarith

lemma hd_cont {d N : ℕ} (hN : 0 < N) (s : Vec d) : Continuous (fun X : Sample d N => hullDist X s) := by
  have : LipschitzWith 2 (fun X : Sample d N => hullDist X s) := by
    apply LipschitzWith.of_dist_le_mul
    intro X Y
    rw [Real.dist_eq, abs_le]
    have a := hd_le hN s X Y
    have b := hd_le hN s Y X
    rw [dist_comm Y X] at b
    push_cast
    constructor <;> linarith
  exact this.continuous

lemma hd_bound {d N : ℕ} (hN : 0 < N) (s : Vec d) (X : Sample d N) :
    hullDist X s ≤ ‖X 0‖ + ‖s‖ + ‖X (Fin.succ ⟨0, hN⟩)‖ := by
  unfold hullDist
  calc Metric.infDist (X 0 + s) (hull X) ≤ dist (X 0 + s) (X (Fin.succ ⟨0, hN⟩)) :=
        Metric.infDist_le_dist_of_mem (mem_hull X _)
    _ ≤ ‖X 0‖ + ‖s‖ + ‖X (Fin.succ ⟨0, hN⟩)‖ := by
        rw [dist_eq_norm]
        calc ‖X 0 + s - X (Fin.succ ⟨0, hN⟩)‖ ≤ ‖X 0 + s‖ + ‖X (Fin.succ ⟨0, hN⟩)‖ :=
              norm_sub_le _ _
          _ ≤ _ := by have := norm_add_le (X 0) s; linarith

lemma hd_neg {d N : ℕ} (s : Vec d) (X : Sample d N) : hullDist (-X) s = hullDist X (-s) := by
  unfold hullDist
  have hh : hull (-X) = (fun v : Vec d => -v) '' hull X := by
    unfold hull
    rw [Set.image_image]
    apply Set.image_congr
    intro w _
    rw [bary_apply, bary_apply, ← Finset.sum_neg_distrib]
    simp
  rw [hh]
  have e : (-X) 0 + s = -(X 0 + -s) := by simp; abel
  rw [e]
  exact Metric.infDist_image (Φ := fun v : Vec d => -v) (IsometryEquiv.neg (Vec d)).isometry

lemma hd_mid {d N : ℕ} (hN : 0 < N) (s : Vec d) (X : Sample d N) :
    hullDist X 0 ≤ (hullDist X s + hullDist X (-s)) / 2 := by
  unfold hullDist
  obtain ⟨a, ha, hda⟩ := (hull_compact X).exists_infDist_eq_dist (hull_nonempty hN X) (X 0 + s)
  obtain ⟨b, hb, hdb⟩ := (hull_compact X).exists_infDist_eq_dist (hull_nonempty hN X) (X 0 + -s)
  have hm : (1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b ∈ hull X :=
    hull_convex X ha hb (by norm_num) (by norm_num) (by norm_num)
  rw [hda, hdb]
  calc Metric.infDist (X 0 + 0) (hull X) ≤ dist (X 0 + 0) ((1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b) :=
        Metric.infDist_le_dist_of_mem hm
    _ = ‖(1 / 2 : ℝ) • (X 0 + s - a) + (1 / 2 : ℝ) • (X 0 + -s - b)‖ := by
        rw [dist_eq_norm]; congr 1
        module
    _ ≤ ‖(1 / 2 : ℝ) • (X 0 + s - a)‖ + ‖(1 / 2 : ℝ) • (X 0 + -s - b)‖ := norm_add_le _ _
    _ = (dist (X 0 + s) a + dist (X 0 + -s) b) / 2 := by
        rw [norm_smul, norm_smul, dist_eq_norm, dist_eq_norm]; norm_num; ring

lemma gauss_neg {d : ℕ} (cov : Matrix (Fin d) (Fin d) ℝ) :
    (multivariateGaussian (0 : Vec d) cov).map (fun v => -v) = multivariateGaussian 0 cov := by
  have hstd : (stdGaussian (Vec d)).map (fun v => -v) = stdGaussian (Vec d) := by
    have := stdGaussian_map (E := Vec d) (LinearIsometryEquiv.neg ℝ)
    simpa using this
  unfold multivariateGaussian
  rw [Measure.map_map (by fun_prop) (by fun_prop)]
  conv_rhs => rw [← hstd]
  rw [Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1
  funext x
  simp

lemma joint_neg {d N : ℕ} (cov : Matrix (Fin d) (Fin d) ℝ) :
    (joint N cov).map (fun X : Sample d N => -X) = joint N cov := by
  unfold joint
  have := Measure.pi_map_pi (μ := fun _ : Fin (N + 1) => multivariateGaussian (0 : Vec d) cov)
    (f := fun _ v => -v) (fun _ => by fun_prop)
  simp only [gauss_neg] at this
  exact this

instance joint_prob {d N : ℕ} (cov : Matrix (Fin d) (Fin d) ℝ) :
    IsProbabilityMeasure (joint N cov) := by
  unfold joint; infer_instance

lemma integrable_norm_eval {d N : ℕ} (cov : Matrix (Fin d) (Fin d) ℝ) (j : Fin (N + 1)) :
    Integrable (fun X : Sample d N => ‖X j‖) (joint N cov) := by
  have hmp : MeasurePreserving (Function.eval j) (joint N cov)
      (multivariateGaussian (0 : Vec d) cov) :=
    measurePreserving_eval (fun _ : Fin (N + 1) => multivariateGaussian (0 : Vec d) cov) j
  have hi : Integrable (fun v : Vec d => ‖v‖) ((joint N cov).map (Function.eval j)) := by
    rw [hmp.map_eq]; exact (IsGaussian.integrable_id).norm
  exact hi.comp_measurable hmp.measurable

end OMA.W255_123556

open MeasureTheory ProbabilityTheory OMA.S_mo_123556 OMA.W255_123556 in
theorem OMA.solution : type_of% @OMA.S_mo_123556.main := by
  intro d N hd hN cov hcov s
  have hint : ∀ t : Vec d, Integrable (fun X : Sample d N => hullDist X t) (joint N cov) := by
    intro t
    refine Integrable.mono' (g := fun X : Sample d N => ‖X 0‖ + ‖t‖ + ‖X (Fin.succ ⟨0, hN⟩)‖)
      (((integrable_norm_eval cov 0).add (integrable_const _)).add (integrable_norm_eval cov _))
      (hd_cont hN t).aestronglyMeasurable ?_
    refine Filter.Eventually.of_forall (fun X => ?_)
    rw [Real.norm_of_nonneg (by unfold hullDist; exact Metric.infDist_nonneg)]
    exact hd_bound hN t X
  refine ⟨hint 0, hint s, ?_⟩
  have hsym : ∫ X, hullDist X (-s) ∂(joint N cov) = ∫ X, hullDist X s ∂(joint N cov) := by
    conv_rhs => rw [← joint_neg cov]
    rw [integral_map (by fun_prop) (hd_cont hN s).aestronglyMeasurable]
    simp only [hd_neg]
  calc ∫ X, hullDist X 0 ∂(joint N cov)
      ≤ ∫ X, (hullDist X s + hullDist X (-s)) / 2 ∂(joint N cov) :=
        integral_mono (hint 0) (((hint s).add (hint (-s))).div_const 2) (hd_mid hN s)
    _ = ∫ X, hullDist X s ∂(joint N cov) := by
        rw [integral_div, integral_add (hint s) (hint (-s)), hsym]; ring
