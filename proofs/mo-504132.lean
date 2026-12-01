import OMAStatements.S_mo_504132
import Mathlib
open OMA.S_mo_504132 Set Filter Topology
open scoped ENNReal
private def A (n : ℕ) : H ℝ :=
  ⟨{0, (n : ℝ)}, isClosed_singleton.union isClosed_singleton⟩
private def B : H ℝ := ⟨{0}, isClosed_singleton⟩
private lemma convA : Tendsto A atTop (@nhds (H ℝ) (wijsman ℝ) B) := by
  rw [wijsman, nhds_induced, Filter.tendsto_comap_iff]
  apply tendsto_pi_nhds.mpr
  intro x
  apply Tendsto.congr' _ tendsto_const_nhds
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * |x|)
  filter_upwards [eventually_ge_atTop N] with n hn
  change Metric.infEDist x {0} = Metric.infEDist x {0, (n : ℝ)}
  rw [show ({0, (n : ℝ)} : Set ℝ) = {0} ∪ {(n : ℝ)} by ext y; simp [or_comm]]
  rw [Metric.infEDist_union, Metric.infEDist_singleton, Metric.infEDist_singleton]
  symm
  apply min_eq_left
  rw [edist_dist, edist_dist]
  apply ENNReal.ofReal_le_ofReal
  rw [Real.dist_eq, Real.dist_eq, sub_zero]
  have hh : (N : ℝ) ≤ n := by exact_mod_cast hn
  linarith [le_abs_self x, neg_le_abs (x - (n : ℝ))]
theorem OMA.solution : type_of% @OMA.S_mo_504132.main := by
  refine ⟨fun x => min x 1, continuous_id.min continuous_const, ?_⟩
  intro hc
  letI : TopologicalSpace (H ℝ) := wijsman ℝ
  have hp : Continuous (fun s : H ℝ => profile s 1) :=
    (continuous_apply 1).comp (show Continuous (@profile ℝ _) from continuous_induced_dom)
  have ht := ((hp.comp hc).tendsto (B : H ℝ)).comp convA
  have he : (fun n : ℕ => profile (push (fun x : ℝ => min x 1) (A n)) 1) =ᶠ[atTop] (fun _ => 0) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    apply Metric.infEDist_zero_of_mem
    apply subset_closure
    refine ⟨(n : ℝ), by simp [A], ?_⟩
    exact min_eq_right (by exact_mod_cast hn)
  have hz : profile (push (fun x : ℝ => min x 1) (B : H ℝ)) 1 = 0 :=
    tendsto_nhds_unique ht (tendsto_const_nhds.congr' he.symm)
  change Metric.infEDist 1 (closure ((fun x : ℝ => min x 1) '' ({0} : Set ℝ))) = 0 at hz
  have hsub : ((fun x : ℝ => min x 1) '' ({0} : Set ℝ)) = ({0} : Set ℝ) := by
    ext y
    simp
  rw [hsub, closure_singleton, Metric.infEDist_singleton] at hz
  norm_num at hz
