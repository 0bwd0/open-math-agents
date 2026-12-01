import OMAStatements.S_mo_510048
import Mathlib
open Set Filter Topology
 theorem OMA.solution : type_of% @OMA.S_mo_510048.main := by
  intro A H _ _ _ _ _ π φ hp hn D hD
  classical
  have hc (a : A) : Continuous (fun x : H => dist (inner ℂ x (π a x)) (φ a)) :=
    (continuous_id.inner (π a).continuous).dist continuous_const
  constructor
  · rintro ⟨v, hv⟩
    obtain ⟨u, hu, hlim⟩ := mem_closure_iff_seq_limit.mp (hD v)
    refine ⟨range u, ?_, ?_, ?_⟩
    · rintro _ ⟨n, rfl⟩; exact hu n
    · exact hlim.isCompact_insert_range.totallyBounded.subset (subset_insert _ _)
    · intro F ε he
      have hall : ∀ᶠ n in atTop, ∀ a ∈ F, dist (inner ℂ (u n) (π a (u n))) (φ a) ≤ ε := by
        apply (Filter.eventually_all_finset F).mpr
        intro a ha
        have ht := (hc a).continuousAt.tendsto.comp hlim
        exact (ht.eventually_lt_const (by simpa [← hv a] using he)).mono fun n h => le_of_lt h
      obtain ⟨n, hh⟩ := hall.exists
      exact ⟨u n, mem_range_self n, hh⟩
  · rintro ⟨S, _, hb, hh⟩
    let T (i : A × {r : ℝ // 0 < r}) : Set H := {x | dist (inner ℂ x (π i.1 x)) (φ i.1) ≤ i.2.val}
    have hclosed (i) : IsClosed (T i) := isClosed_le (hc i.1) continuous_const
    have hf (u : Finset (A × {r : ℝ // 0 < r})) : (closure S ∩ ⋂ i ∈ u, T i).Nonempty := by
      by_cases hu : u.Nonempty
      · let e := u.inf' hu (fun i => i.2.val)
        have he : 0 < e := (Finset.lt_inf'_iff _).mpr fun i _ => i.2.property
        obtain ⟨x,hx,hm⟩ := hh (u.image Prod.fst) e he
        refine ⟨x, subset_closure hx, mem_iInter₂.mpr fun i hi => ?_⟩
        exact (hm i.1 (Finset.mem_image_of_mem _ hi)).trans (Finset.inf'_le _ hi)
      · obtain ⟨x,hx,_⟩ := hh ∅ 1 one_pos
        exact ⟨x, subset_closure hx, mem_iInter₂.mpr fun i hi => (hu ⟨i,hi⟩).elim⟩
    obtain ⟨v, _, hv⟩ := (isCompact_iff_totallyBounded_isComplete.mpr
      ⟨hb.closure, isClosed_closure.isComplete⟩).inter_iInter_nonempty T hclosed hf
    refine ⟨v, fun a => ?_⟩
    apply Eq.symm
    apply dist_le_zero.mp
    apply le_of_forall_gt_imp_ge_of_dense
    intro ε he
    exact mem_iInter.mp hv (a, ⟨ε,he⟩)
