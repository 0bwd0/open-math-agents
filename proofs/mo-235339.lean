import OMAStatements.S_mo_235339
import Mathlib
open Set OMA.S_mo_235339
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_235339.main := by
  intro n hn M I _ a
  letI := a.top
  have imageOpen (i : I) (V : Set (E n)) (hV : IsOpen V) (hVU : V ⊆ a.U i) : IsOpen (a.p i '' V) := by
    intro j
    let D := a.U j ∩ a.p j ⁻¹' (a.p i '' a.U i)
    have eqn : a.U j ∩ a.p j ⁻¹' (a.p i '' V) = D ∩ a.change j i ⁻¹' V := by
      ext x
      constructor
      · rintro ⟨hx,y,hy,he⟩
        have hd : x ∈ D := ⟨hx,y,hVU hy,he⟩
        obtain ⟨hm,hp⟩ := a.coords j i x hd
        refine ⟨hd,?_⟩
        change a.change j i x ∈ V
        rwa [a.inj i hm (hVU hy) (hp.trans he.symm)]
      · rintro ⟨hd,hv⟩
        exact ⟨hd.1,_,hv,(a.coords j i x hd).2⟩
    rw [eqn]
    exact (a.smooth j i).continuousOn.isOpen_inter_preimage (a.overlapOpen j i) hV
  constructor
  · intro ht i j
    apply isOpen_prod_iff.mpr
    rintro x y ⟨hx,hy,hne⟩
    obtain ⟨s,t,hs,ht',hxs,hyt,hdis⟩ := t2_separation hne
    refine ⟨_,_,hs i,ht' j,⟨hx,hxs⟩,⟨hy,hyt⟩,?_⟩
    rintro ⟨u,v⟩ ⟨hu,hv⟩
    exact ⟨hu.1,hv.1,fun e => Set.disjoint_left.mp hdis hu.2 (e ▸ hv.2)⟩
  · intro h
    constructor
    intro m k hne
    obtain ⟨i,x,hx,rfl⟩ := a.cover m
    obtain ⟨j,y,hy,rfl⟩ := a.cover k
    obtain ⟨s,t,hs,ht,hxs,hyt,hsub⟩ := isOpen_prod_iff.mp (h i j) x y ⟨hx,hy,hne⟩
    have hsu : s ⊆ a.U i := fun u hu => (hsub (show (u,y) ∈ s ×ˢ t from ⟨hu,hyt⟩)).1
    have htu : t ⊆ a.U j := fun v hv => (hsub (show (x,v) ∈ s ×ˢ t from ⟨hxs,hv⟩)).2.1
    refine ⟨_,_,imageOpen i s hs hsu,imageOpen j t ht htu,⟨_,hxs,rfl⟩,⟨_,hyt,rfl⟩,Set.disjoint_left.mpr ?_⟩
    rintro z ⟨u,hu,rfl⟩ ⟨v,hv,he⟩
    exact (hsub (show (u,v) ∈ s ×ˢ t from ⟨hu,hv⟩)).2.2 he.symm
