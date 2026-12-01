import OMAStatements.S_mo_285978
import Mathlib
open OMA.S_mo_285978

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_285978.main) := by
  intro h
  let Z : Set (ℝ × ℝ) := {x | 1 ≤ x.1 * x.2}
  have hc : IsClosed Z := isClosed_le continuous_const (continuous_fst.mul continuous_snd)
  let f : Z → ℝ := fun z => (z.val.2 ^ 2)⁻¹
  have hf : Continuous f := by
    apply Continuous.inv₀ ((continuous_snd.comp continuous_subtype_val).pow 2)
    intro z
    apply pow_ne_zero
    intro hz
    have hh := z.property
    change 1 ≤ z.val.1 * z.val.2 at hh
    change z.val.2 = 0 at hz
    rw [hz, mul_zero] at hh
    norm_num at hh
  let g : Z → Z × ℝ := fun z => (z, f z)
  have hg : Topology.IsEmbedding g := by
    apply Topology.IsEmbedding.of_comp (continuous_id.prodMk hf) continuous_fst
    exact Topology.IsEmbedding.id
  let d := MetricSpace.induced g hg.injective inferInstance
  have hd : d.toUniformSpace.toTopologicalSpace = (inferInstance : TopologicalSpace Z) := hg.eq_induced.symm
  have hs (a b : Z) (hab : a.val.2 = b.val.2) : δ d a b = dist a.val.1 b.val.1 := by
    change max (max (dist a.val.1 b.val.1) (dist a.val.2 b.val.2)) (dist ((a.val.2^2)⁻¹) ((b.val.2^2)⁻¹)) = _
    simp [hab, dist_nonneg]
  obtain ⟨D,hD,hfib,hdom⟩ := h ℝ ℝ Z hc d hd hs
  have cont : Continuous (fun x : ℝ × ℝ => D.dist x (1,1)) := by
    have hh : @Continuous (ℝ × ℝ) ℝ D.toUniformSpace.toTopologicalSpace inferInstance (fun x => D.dist x (1,1)) :=
      @Continuous.dist _ _ D.toPseudoMetricSpace D.toUniformSpace.toTopologicalSpace id (fun _ => (1,1)) (@continuous_id _ D.toUniformSpace.toTopologicalSpace) (@continuous_const _ _ D.toUniformSpace.toTopologicalSpace D.toUniformSpace.toTopologicalSpace _)
    rw [hD] at hh
    exact hh
  have c : Continuous (fun t : ℝ => D.dist (0,t) (1,1)) := cont.comp (continuous_const.prodMk continuous_id)
  obtain ⟨M,hM⟩ := IsCompact.bddAbove_image (K := Set.Icc (0:ℝ) 1) isCompact_Icc c.continuousOn
  let r := |M| + 3
  have hr : 1 < r := by dsimp [r]; linarith [abs_nonneg M]
  have hpos : 0 < r := by linarith
  let a : Z := ⟨(r,r⁻¹), by change 1 ≤ r * r⁻¹; simp [ne_of_gt hpos]⟩
  let b : Z := ⟨(1,1), by norm_num [Z]⟩
  have lower : r^2 - 1 ≤ δ d a b := by
    change _ ≤ max _ (dist ((r⁻¹ ^ 2)⁻¹) (((1:ℝ)^2)⁻¹))
    apply le_trans _ (le_max_right _ _)
    rw [Real.dist_eq, inv_pow, inv_inv, one_pow, inv_one]
    exact le_abs_self _
  have ub : D.dist (0,r⁻¹) (1,1) ≤ M := hM ⟨r⁻¹, ⟨inv_nonneg.mpr hpos.le, inv_le_one_of_one_le₀ hr.le⟩, rfl⟩
  have tri : D.dist a.val b.val ≤ D.dist (r,r⁻¹) (0,r⁻¹) + D.dist (0,r⁻¹) (1,1) := D.dist_triangle _ _ _
  have hfiber : D.dist (r,r⁻¹) (0,r⁻¹) = dist r 0 := hfib (r⁻¹) r 0
  rw [hfiber, Real.dist_eq, sub_zero, abs_of_pos hpos] at tri
  have bound : r^2 - 1 ≤ r + M := lower.trans ((hdom a b).trans (tri.trans (add_le_add le_rfl ub)))
  dsimp [r] at bound
  nlinarith [sq_nonneg |M|, abs_nonneg M, le_abs_self M]
