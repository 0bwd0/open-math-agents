import OMAStatements.S_mo_294682
import Mathlib
open Set Topology
theorem OMA.solution : type_of% @OMA.S_mo_294682.main := by
  intro X V _ _ _ _ π n hn frame S hS
  have hproper : IsProperMap (fun v : V => n v ^ 2) := by
    rw [isProperMap_iff_isCompact_preimage]
    refine ⟨hn.pow 2, ?_⟩
    intro K hK
    obtain ⟨R,hR⟩ := hK.bddAbove
    choose U ho hx φ hc he hs using frame
    have shrink (x : X) := exists_compact_subset (ho x) (hx x)
    choose C hC hcx hcu using shrink
    obtain ⟨t,ht⟩ := isCompact_univ.elim_finite_subcover (fun x => interior (C x)) (fun _ => isOpen_interior) (by intro x _; exact mem_iUnion.mpr ⟨x, hcx x⟩)
    let D (x : X) : Set (U x) := Subtype.val ⁻¹' C x
    have hd (x : X) : IsCompact (D x) := by
      apply IsInducing.subtypeVal.isCompact_iff.mpr
      simpa [D, image_preimage_eq_inter_range, Subtype.range_coe, inter_eq_left.mpr (hcu x)] using hC x
    have big := (t.finite_toSet.isCompact_biUnion fun x _ => ((hd x).prod (isCompact_closedBall (0 : ℂ) (|R| + 1))).image (hc x))
    apply big.of_isClosed_subset (hK.isClosed.preimage (hn.pow 2))
    intro v hv
    obtain ⟨x,hxt,hxC⟩ := mem_iUnion₂.mp (ht (mem_univ (π v)))
    have hm := interior_subset hxC
    obtain ⟨p,rfl⟩ := hs x v (hcu x hm)
    apply mem_iUnion₂.mpr
    refine ⟨x,hxt,p,⟨?_,?_⟩,rfl⟩
    · simpa [D, (he x p).1] using hm
    · rw [Metric.mem_closedBall, dist_zero_right]
      have hr := hR hv
      change n (φ x p) ^ 2 ≤ R at hr
      rw [(he x p).2] at hr
      nlinarith [le_abs_self R, sq_nonneg (‖p.2‖ - 1)]
  exact hproper.restrict hS
