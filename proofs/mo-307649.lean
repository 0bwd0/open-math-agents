import OMAStatements.S_mo_307649
import Mathlib
open TopologicalSpace Set Topology OMA.S_mo_307649

theorem OMA.solution : type_of% @OMA.S_mo_307649.main := by
  classical
  intro E g v sep S hc
  let d := denseSeq E
  have hd := denseRange_denseSeq E
  choose f hf hval using fun n => exists_dual_vector'' ℝ (d n)
  let F := fun x : E => fun n : ℕ => f n x
  have inj : Function.Injective F := by
    intro x y h
    by_contra hn
    have hp : 0 < ‖x-y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hn)
    obtain ⟨n,hn⟩ := Metric.denseRange_iff.mp hd (x-y) (‖x-y‖/3) (by positivity)
    have hz : f n (x-y) = 0 := by simpa [map_sub, sub_eq_zero] using congrFun h n
    have hb := (f n).le_opNorm (d n - (x-y))
    rw [map_sub, hz, sub_zero, hval, Real.norm_eq_abs] at hb
    change |‖d n‖| ≤ _ at hb
    rw [abs_norm] at hb
    have ht := norm_sub_norm_le (x-y) (d n)
    change dist (x-y) (d n) < _ at hn
    rw [dist_eq_norm, norm_sub_rev] at hn
    nlinarith [mul_le_mul_of_nonneg_right (hf n) (norm_nonneg (d n - (x-y))), norm_sub_rev (x-y) (d n)]
  let ev := fun x : E => fun l : E →L[ℝ] ℝ => l x
  have hev := @continuous_induced_dom _ _ ev (inferInstance : TopologicalSpace ((E →L[ℝ] ℝ) → ℝ))
  letI : TopologicalSpace E := weak E
  have hF : Continuous F := continuous_pi fun n => (continuous_apply (f n)).comp hev
  letI : CompactSpace (closure S) := isCompact_iff_compactSpace.mp hc
  have he := (hF.comp (continuous_subtype_val (p := fun x => x ∈ closure S))).isClosedEmbedding (inj.comp Subtype.val_injective)
  letI : MetrizableSpace (closure S) := he.isEmbedding.metrizableSpace
  exact (Topology.IsEmbedding.inclusion (subset_closure (s := S))).metrizableSpace
