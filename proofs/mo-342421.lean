import OMAStatements.S_mo_342421
import Mathlib
open Set Metric

private theorem plane : OMA.S_mo_342421.PlaneClaim := by
  intro Ω hn ho _ hp hc f g hf hg hgf hfg df dg A hA hbd
  obtain ⟨v,hv⟩ : (frontier Ω).Nonempty := Set.nonempty_iff_ne_empty.mpr (fun h => (frontier_eq_empty_iff.mp h).elim hn.ne_empty hp)
  obtain ⟨R,hR⟩ := hc.isBounded.subset_closedBall (0 : ℂ)
  let T := max R ‖v‖ + 1
  have hvt : ‖v‖ < T := by dsimp [T]; linarith [le_max_right R ‖v‖]
  have hrt : R < T := by dsimp [T]; linarith [le_max_left R ‖v‖]
  have hs : sphere (0:ℂ) T ⊆ Ω := by
    intro x hx
    by_contra hn
    have hh := hR hn
    simp only [mem_sphere, dist_zero_right] at hx
    simp only [mem_closedBall, dist_zero_right] at hh
    linarith
  let K := (closedBall (0:ℂ) T ∩ closure Ω) \ A
  have hK : IsCompact K := ((isCompact_closedBall _ _).inter_right isClosed_closure).diff hA
  have hk : K ⊆ Ω := by
    intro x hx
    by_contra h
    exact hx.2 (hbd ⟨hx.1.2, fun hi => h (interior_subset hi)⟩)
  let L := K ∪ sphere (0:ℂ) T
  have hl : L ⊆ Ω := union_subset hk hs
  have hL : IsCompact L := hK.union (isCompact_sphere _ _)
  have hT : (T:ℂ) ∈ sphere (0:ℂ) T := by simpa only [mem_sphere,dist_zero_right] using Complex.norm_of_nonneg ((norm_nonneg v).trans hvt.le)
  obtain ⟨b,hb,hmax⟩ := hL.exists_isMaxOn (show L.Nonempty from ⟨_,Or.inr hT⟩) (df.continuousOn.norm.mono hl)
  have hbl : ‖f b‖ < 1 := by simpa using hf (hl hb)
  let r := (‖f b‖ + 1) / 2
  have hr : ‖f b‖ < r := by dsimp [r]; linarith
  have hr1 : r < 1 := by dsimp [r]; linarith
  have hcball : closedBall (0:ℂ) r ⊆ ball 0 1 := closedBall_subset_ball hr1
  have hcomp := (isCompact_closedBall (0:ℂ) r).image_of_continuousOn (dg.continuousOn.mono hcball)
  have hvn : v ∉ g '' closedBall (0:ℂ) r := by
    rintro ⟨w,hw,rfl⟩
    exact hv.2 (ho.interior_eq.symm ▸ hg (hcball hw))
  have hopen : IsOpen (ball (0:ℂ) T \ g '' closedBall 0 r) := isOpen_ball.sdiff hcomp.isClosed
  obtain ⟨x,hx,hxo⟩ := (_root_.mem_closure_iff.mp hv.1) _ hopen ⟨by simpa using hvt,hvn⟩
  have hxr : r < ‖f x‖ := by
    by_contra! h
    exact hx.2 ⟨f x,by simpa using h,hgf hxo⟩
  let S := sphere (0:ℂ) ‖f x‖
  have hxu : ‖f x‖ < 1 := by simpa using hf hxo
  have hS : S ⊆ ball 0 1 := sphere_subset_ball hxu
  have hconn : IsPreconnected ((fun w => ‖g w‖) '' S) := (isPreconnected_sphere (by norm_num [Complex.rank_real_complex]) (0:ℂ) _).image _ (dg.continuousOn.norm.mono hS)
  have hfx : f x ∈ S := by simp [S]
  have hsmall : ‖x‖ ∈ (fun w => ‖g w‖) '' S := ⟨f x,hfx,by simp only [hgf hxo]⟩
  refine ⟨1 - ‖f x‖, by linarith, by linarith [norm_nonneg (f b)], ?_⟩
  intro z hz he
  have heq : ‖f z‖ = ‖f x‖ := by linarith
  have hzS : f z ∈ S := by simpa [S] using heq
  have hzT : ‖z‖ < T := by
    by_contra! h
    have hbig : ‖z‖ ∈ (fun w => ‖g w‖) '' S := ⟨f z,hzS,by simp only [hgf hz]⟩
    have hxt : ‖x‖ < T := by simpa using hx.1
    obtain ⟨w,hw,hwt⟩ := hconn.ordConnected.out hsmall hbig (show T ∈ Icc ‖x‖ ‖z‖ from ⟨hxt.le,h⟩)
    have hws : g w ∈ sphere (0:ℂ) T := by simpa using hwt
    have hm := hmax (show g w ∈ L from Or.inr hws)
    have hew : ‖w‖ = ‖f x‖ := by simpa [S] using hw
    change ‖f (g w)‖ ≤ ‖f b‖ at hm
    rw [hfg (hS hw)] at hm
    linarith
  by_contra h
  have hm := hmax (show z ∈ L from Or.inl ⟨⟨by simpa using hzT.le,subset_closure hz⟩,h⟩)
  change ‖f z‖ ≤ ‖f b‖ at hm
  linarith

theorem OMA.solution : type_of% @OMA.S_mo_342421.main := by
  refine ⟨plane, ?_⟩
  intro U hU hi _ _ f hf hmap A hA hb
  let K := closure U \ OnePoint.some '' A
  have hK : IsCompact K := isClosed_closure.isCompact.diff (OnePoint.isOpenMap_coe A hA)
  have hk : K ⊆ U := by
    intro z hz
    by_contra h
    have hne : z ≠ OnePoint.infty := fun he => h (he ▸ hi)
    obtain ⟨w,rfl⟩ := OnePoint.ne_infty_iff_exists.mp hne
    apply hz.2
    refine ⟨w,hb ⟨?_,fun hh => h (show w ∈ OnePoint.some ⁻¹' U from interior_subset hh)⟩,rfl⟩
    exact OnePoint.isOpenMap_coe.preimage_closure_subset_closure_preimage hz.1
  have hne : K.Nonempty := by
    refine ⟨OnePoint.infty,subset_closure hi,?_⟩
    rintro ⟨w,_,hw⟩
    exact OnePoint.coe_ne_infty w hw
  obtain ⟨b,hb,hm⟩ := hK.exists_isMaxOn hne (hf.norm.mono hk)
  have hbl : ‖f b‖ < 1 := by simpa using hmap (hk hb)
  refine ⟨(1 - ‖f b‖)/2, by linarith, by linarith [norm_nonneg (f b)], ?_⟩
  intro ε _ he z hz heq
  by_contra h
  have hmz := hm (show z ∈ K from ⟨subset_closure hz,h⟩)
  change ‖f z‖ ≤ ‖f b‖ at hmz
  linarith
