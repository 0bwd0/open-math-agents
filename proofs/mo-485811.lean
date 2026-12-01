import OMAStatements.S_mo_485811
import Mathlib
open OMA.S_mo_485811
private abbrev G := SimpleGraph.pathGraph 3

private theorem endpoint (a : (↑G.edgeSet : Type)) (h : (0 : Fin 3) ∈ a.val) : a.val = s(0,1) := by
  obtain ⟨j,hj⟩ := h
  have hm := a.property
  rw [hj, SimpleGraph.mem_edgeSet, SimpleGraph.pathGraph_adj] at hm
  have hj1 : j = 1 := by
    apply Fin.ext
    change 0 + 1 = j.val ∨ j.val + 1 = 0 at hm
    change j.val = 1
    omega
  simpa [hj1] using hj

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_485811.main) := by
  intro h
  obtain ⟨R⟩ := h (Fin 3) G (SimpleGraph.pathGraph_connected 2)
  letI := R.ord
  letI := R.bounds
  let v := (R.vertex 0).val
  have hv : R.rank v = 1 := (R.vertex 0).property
  have uniq (x y : R.P) (hx : R.rank x = 2) (hy : R.rank y = 2) (ax : v ≤ x) (ay : v ≤ y) : x = y := by
    let e := R.edge.symm ⟨x,hx⟩
    let f := R.edge.symm ⟨y,hy⟩
    have he : (0 : Fin 3) ∈ e.val := (R.incident 0 e).mpr (by simpa [e,v] using ax)
    have hf : (0 : Fin 3) ∈ f.val := (R.incident 0 f).mpr (by simpa [f,v] using ay)
    have hef : e = f := Subtype.ext ((endpoint e he).trans (endpoint f hf).symm)
    simpa [e,f] using congrArg (fun t => (R.edge t).val) hef
  have hh : 3 ≤ R.height := by
    by_contra! hh
    have H (e : (↑G.edgeSet : Type)) : (R.edge e).val = ⊤ := by
      by_contra hn
      have ht := R.strictRank (lt_top_iff_ne_top.mpr hn)
      rw [(R.edge e).property,R.greatestRank] at ht
      omega
    let a : (↑G.edgeSet : Type) := ⟨s(0,1), (G.mem_edgeSet).mpr (SimpleGraph.pathGraph_adj.mpr (by decide))⟩
    let b : (↑G.edgeSet : Type) := ⟨s(1,2), (G.mem_edgeSet).mpr (SimpleGraph.pathGraph_adj.mpr (by decide))⟩
    have hab : a = b := R.edge.injective (Subtype.ext ((H a).trans (H b).symm))
    exact (by decide : s((0 : Fin 3),1) ≠ s(1,2)) (congrArg Subtype.val hab)
  obtain ⟨C,hC,hsub⟩ := (IsChain.singleton (r := (· ≤ ·)) (a := v)).exists_maxChain
  have hvC : v ∈ C := hsub (Set.mem_singleton v)
  obtain ⟨b,⟨hbC,hb⟩,_⟩ := R.graded C hC 3 hh
  have hvb : v < b := by
    rcases hC.1.total hvC hbC with H|H
    · exact lt_of_le_of_ne H (fun e => by rw [e,hb] at hv; contradiction)
    · have ht := R.strictRank.monotone H; omega
  obtain ⟨x,y,hne,H⟩ := R.diamond v b hvb (by omega)
  have hx := (H x).2 (Or.inl rfl)
  have hy := (H y).2 (Or.inr rfl)
  have mid (z : R.P) (ha : v < z ∧ z < b) : R.rank z = 2 := by
    have h1 := R.strictRank ha.1
    have h2 := R.strictRank ha.2
    omega
  exact hne (uniq x y (mid x hx) (mid y hy) hx.1.le hy.1.le)
