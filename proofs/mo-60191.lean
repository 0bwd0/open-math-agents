import OMAStatements.S_mo_60191


namespace TriangleSurface

open Set MeasureTheory
open scoped ENNReal
noncomputable section

abbrev Plane := ℝ × ℝ
abbrev Space := Plane × ℝ

def triangle : Set Plane := {p | -1 ≤ p.1 ∧ -1 ≤ p.2 ∧ p.1+p.2 ≤ 1}
def strictTriangle : Set Plane := {p | -1 < p.1 ∧ -1 < p.2 ∧ p.1+p.2 < 1}
def prism (t : ℝ) := triangle ×ˢ Icc (-t) t

def plus {E : Type*} [TopologicalSpace E] [Neg E] (C : Set E) :=
  {p ∈ frontier C | -p ∉ C}
def minus {E : Type*} [TopologicalSpace E] [Neg E] (C : Set E) :=
  {p ∈ frontier C | -p ∈ interior C}

lemma strict_interior : strictTriangle ⊆ interior triangle := by
  have op : IsOpen strictTriangle :=
    (isOpen_lt continuous_const continuous_fst).inter ((isOpen_lt continuous_const
      continuous_snd).inter (isOpen_lt (continuous_fst.add continuous_snd) continuous_const))
  apply op.subset_interior_iff.mpr
  rintro p ⟨hx,hy,hs⟩
  exact ⟨hx.le,hy.le,hs.le⟩

lemma closed_triangle : IsClosed triangle :=
  (isClosed_le continuous_const continuous_fst).inter ((isClosed_le continuous_const
    continuous_snd).inter (isClosed_le (continuous_fst.add continuous_snd) continuous_const))

private lemma closed_prism (t : ℝ) : IsClosed (prism t) := closed_triangle.prod isClosed_Icc

def left (q : Plane) : Space := ((-1,q.1),q.2)

def cap (t : ℝ) (q : Plane) : Space := (q,t)

def capPatch : Set Plane := Icc (5/4) (3/2) ×ˢ Icc (-3/4) (-1/2)
def sidePatch (t : ℝ) : Set Plane := Icc (1/4) (1/2) ×ˢ Icc (-t/2) (t/2)

lemma bottomHeight {p : Plane} (hp : p ∈ triangle) :
    p.1 ≤ 2 ∧ p.2 ≤ 2 := by
  rcases hp with ⟨hx,hy,hs⟩
  constructor <;> linarith

lemma capPatch_subset {t : ℝ} (ht : 0 < t) : cap t '' capPatch ⊆ plus (prism t) := by
  rintro _ ⟨⟨x,y⟩,⟨⟨hx,hx'⟩,hy,hy'⟩,rfl⟩
  constructor
  · rw [frontier, (closed_prism t).closure_eq]
    constructor
    · change (-1 ≤ x ∧ -1 ≤ y ∧ x+y ≤ 1) ∧ -t ≤ t ∧ t ≤ t
      dsimp at hx hx' hy hy'
      grind
    · rw [prism, interior_prod_eq, interior_Icc]
      rintro ⟨_,_,h⟩
      exact (lt_irrefl _) h
  · rintro ⟨⟨h,_⟩,_⟩
    change (-1:ℝ) ≤ -x at h
    linarith

lemma sidePatch_subset {t : ℝ} (ht : 0 < t) : left '' sidePatch t ⊆ minus (prism t) := by
  rintro _ ⟨⟨y,z⟩,⟨⟨hy,hy'⟩,hz,hz'⟩,rfl⟩
  constructor
  · rw [frontier, (closed_prism t).closure_eq]
    constructor
    · change (-1 ≤ (-1:ℝ) ∧ -1 ≤ y ∧ -1+y ≤ 1) ∧ -t ≤ z ∧ z ≤ t
      dsimp at hy hy' hz hz'
      grind
    · rw [prism, interior_prod_eq]
      rintro ⟨hi,_⟩
      have sub : triangle ⊆ Ici (-1) ×ˢ (univ : Set ℝ) := fun _ h => ⟨h.1,Set.mem_univ _⟩
      have := interior_mono sub hi
      rw [interior_prod_eq, interior_Ici] at this
      exact lt_irrefl (-1 : ℝ) this.1
  · rw [prism, interior_prod_eq, interior_Icc]
    exact ⟨strict_interior ⟨by norm_num [left],by dsimp [left]; linarith,
      by dsimp [left]; linarith⟩,by dsimp [left]; linarith,by dsimp [left]; linarith⟩

lemma prism_compact (t : ℝ) : IsCompact (prism t) := by
  apply IsCompact.prod _ isCompact_Icc
  apply (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset closed_triangle
  intro p hp
  have hu := bottomHeight hp
  exact ⟨⟨hp.1,hu.1⟩,hp.2.1,hu.2⟩

lemma prism_convex (t : ℝ) : Convex ℝ (prism t) := by
  apply Convex.prod _ (convex_Icc ..)
  intro p hp q hq a b ha hb hab
  obtain ⟨hp₁,hp₂,hp₃⟩ := hp
  obtain ⟨hq₁,hq₂,hq₃⟩ := hq
  change -1 ≤ a*p.1+b*q.1 ∧ -1 ≤ a*p.2+b*q.2 ∧ a*p.1+b*q.1+(a*p.2+b*q.2) ≤ 1
  exact ⟨by nlinarith [mul_le_mul_of_nonneg_left hp₁ ha,mul_le_mul_of_nonneg_left hq₁ hb],
    by nlinarith [mul_le_mul_of_nonneg_left hp₂ ha,mul_le_mul_of_nonneg_left hq₂ hb],
    by nlinarith [mul_le_mul_of_nonneg_left hp₃ ha,mul_le_mul_of_nonneg_left hq₃ hb]⟩

end
end TriangleSurface

namespace TriangleSurface
open Set MeasureTheory
noncomputable section

def cycle : Plane ≃ᵐ Plane where
  toFun p := (p.2,-(p.2+p.1))
  invFun p := (-(p.2+p.1),p.1)
  left_inv p := by ext <;> simp
  right_inv p := by ext <;> simp
  measurable_toFun := by
    change Measurable (fun p : Plane => (p.2,-(p.2+p.1)))
    fun_prop
  measurable_invFun := by
    change Measurable (fun p : Plane => (-(p.2+p.1),p.1))
    fun_prop

lemma cycle_preserves : MeasurePreserving cycle volume volume := by
  let shear := measurePreserving_prod_add_swap (volume : Measure ℝ) volume
  let flip := (MeasurePreserving.id (volume : Measure ℝ)).prod
    (Measure.measurePreserving_neg (volume : Measure ℝ))
  exact flip.comp shear

end
end TriangleSurface

namespace TriangleSurface.Wide
open Set MeasureTheory
open scoped ENNReal NNReal
noncomputable section

abbrev U (n : ℕ) := Fin n → ℝ
abbrev W (n : ℕ) := Plane × U (n+1)
abbrev WallPar (n : ℕ) := ℝ × U (n+1)
abbrev CapPar (n : ℕ) := Plane × U n
def box (n : ℕ) (t : ℝ) := (univ : Set (Fin n)).pi fun _ => Icc (-t) t
def body (n : ℕ) (t : ℝ) : Set (W n) := triangle ×ˢ box (n+1) t
private lemma box_mem {n} {v : U n} {t : ℝ} : v ∈ box n t ↔ ∀ i, -t ≤ v i ∧ v i ≤ t := by
  change (∀ i ∈ (univ : Set (Fin n)), v i ∈ Icc (-t) t) ↔ _
  simp only [mem_univ,true_implies,mem_Icc]
private lemma box_int {n} {v : U n} {t : ℝ} :
    v ∈ interior (box n t) ↔ ∀ i, -t < v i ∧ v i < t := by
  rw [box,interior_pi_set (Set.toFinite _)]
  simp [Set.mem_pi]
private lemma box_compact (n) (t : ℝ) : IsCompact (box n t) :=
  isCompact_univ_pi fun _ => isCompact_Icc
private lemma box_volume (n) (t : ℝ) :
    volume (box n t) = ENNReal.ofReal (2*t)^n := by
  rw [box,volume_pi_pi]
  simp [Real.volume_Icc,two_mul]

private lemma triangle_compact : IsCompact triangle := by
  apply (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset closed_triangle
  intro p hp
  exact ⟨⟨hp.1,(bottomHeight hp).1⟩,hp.2.1,(bottomHeight hp).2⟩

theorem compact (n) (t : ℝ) : IsCompact (body n t) := triangle_compact.prod (box_compact ..)
theorem convex (n) (t : ℝ) : Convex ℝ (body n t) := by
  apply Convex.prod
  · intro p hp q hq a b ha hb hab
    have h := prism_convex 1 (show (p,(0:ℝ)) ∈ prism 1 from ⟨hp,by norm_num [Icc]⟩)
      (show (q,(0:ℝ)) ∈ prism 1 from ⟨hq,by norm_num [Icc]⟩) ha hb hab
    exact h.1
  · exact convex_pi fun _ _ => convex_Icc ..

theorem zero_int {n} {t : ℝ} (ht : 0 < t) : (0 : W n) ∈ interior (body n t) := by
  rw [body,interior_prod_eq]
  exact ⟨strict_interior ⟨by norm_num,by norm_num,by norm_num⟩,
    box_int.mpr (fun i => ⟨by simpa using ht,ht⟩)⟩

def wl {n} (q : WallPar n) : W n := ((-1,q.1),q.2)
def wb {n} (q : WallPar n) : W n := ((q.1,-1),q.2)
def wd {n} (q : WallPar n) : W n := ((q.1,1-q.1),q.2)
def cp {n} (i : Fin (n+1)) (b : ℝ) (q : CapPar n) : W n := (q.1,i.insertNth b q.2)
def walls (n) (t : ℝ) : Set (WallPar n) := Icc (-1) 2 ×ˢ box (n+1) t
def caps (n) (t : ℝ) : Set (CapPar n) := capPatch ×ˢ box n t
def mins (n) (t : ℝ) : Set (WallPar n) := Icc (1/4) (1/2) ×ˢ box (n+1) (t/2)

private lemma wl_iso (n) : Isometry (@wl n) := by
  apply Isometry.of_dist_eq; intro p q; simp [wl,Prod.dist_eq]
private lemma wb_iso (n) : Isometry (@wb n) := by
  apply Isometry.of_dist_eq; intro p q; simp [wb,Prod.dist_eq]
private lemma wd_iso (n) : Isometry (@wd n) := by
  apply Isometry.of_dist_eq
  intro p q
  have h : dist (1-p.1) (1-q.1) = dist p.1 q.1 := by
    rw [Real.dist_eq,Real.dist_eq,show 1-p.1-(1-q.1) = -(p.1-q.1) by ring,abs_neg]
  simp only [wd,Prod.dist_eq,h,max_self]
private lemma cp_iso {n} (i : Fin (n+1)) (b : ℝ) : Isometry (cp i b) := by
  apply Isometry.of_dist_eq
  intro p q
  simp [cp,Prod.dist_eq,Fin.dist_insertNth_insertNth]

private lemma tri_boundary {x y : ℝ} (hp : (x,y) ∈ triangle)
    (hn : (x,y) ∉ interior triangle) : x = -1 ∨ y = -1 ∨ x+y=1 := by
  obtain ⟨hx,hy,hs⟩ := hp
  by_contra! h
  exact hn (strict_interior ⟨by grind,by grind,by grind⟩)

lemma minus_wall {n} (t : ℝ) : minus (body n t) ⊆
    wl '' walls n t ∪ wb '' walls n t ∪ wd '' walls n t := by
  rintro ⟨⟨x,y⟩,v⟩ ⟨hf,hneg⟩
  rw [frontier,(compact n t).isClosed.closure_eq] at hf
  obtain ⟨⟨hxy,hv⟩,hn⟩ := hf
  have hb := bottomHeight hxy
  rw [body,interior_prod_eq] at hn hneg
  have hi : v ∈ interior (box (n+1) t) := by
    apply box_int.mpr
    intro i
    have h := box_int.mp hneg.2 i
    change -t < -v i ∧ -v i < t at h
    grind
  rcases tri_boundary hxy (fun h => hn ⟨h,hi⟩) with he|he|he
  · subst x; exact Or.inl (Or.inl ⟨(y,v),⟨⟨hxy.2.1,hb.2⟩,hv⟩,rfl⟩)
  · subst y; exact Or.inl (Or.inr ⟨(x,v),⟨⟨hxy.1,hb.1⟩,hv⟩,rfl⟩)
  · exact Or.inr ⟨(x,v),⟨⟨hxy.1,hb.1⟩,hv⟩,by simp [wd]; linarith⟩

lemma cap_plus {n} {t : ℝ} (ht : 0 < t) :
    cp (0 : Fin (n+1)) t '' caps n t ⊆ plus (body n t) := by
  rintro _ ⟨⟨p,v⟩,⟨hp,hv⟩,rfl⟩
  have h := capPatch_subset ht (show cap t p ∈ cap t '' capPatch from ⟨p,hp,rfl⟩)
  rcases h with ⟨hf,he⟩
  rw [frontier,(prism_compact t).isClosed.closure_eq] at hf
  have hu : (0 : Fin (n+1)).insertNth t v ∈ box (n+1) t := by
    apply box_mem.mpr
    intro i
    refine Fin.succAboveCases (0 : Fin (n+1)) ?_ ?_ i
    · simp [ht.le]
    · intro j; simpa using box_mem.mp hv j
  constructor
  · rw [frontier,(compact n t).isClosed.closure_eq]
    refine ⟨⟨hf.1.1,hu⟩,?_⟩
    rw [body,interior_prod_eq]
    rintro ⟨_,hv'⟩
    have hh := (box_int.mp hv' 0).2
    simp [cp] at hh
  · rintro ⟨hneg,_⟩
    exact he ⟨hneg,by change -t ≤ -t ∧ -t ≤ t; grind⟩

lemma side_minus {n} {t : ℝ} (ht : 0 < t) : wl '' mins n t ⊆ minus (body n t) := by
  rintro _ ⟨⟨y,v⟩,⟨hy,hv⟩,rfl⟩
  have h := sidePatch_subset ht (show left (y,0) ∈ left '' sidePatch t from
    ⟨(y,0),⟨hy,by change -t/2 ≤ 0 ∧ 0 ≤ t/2; grind⟩,rfl⟩)
  obtain ⟨hf,hi⟩ := h
  rw [frontier,(prism_compact t).isClosed.closure_eq] at hf
  rw [prism,interior_prod_eq] at hi
  constructor
  · rw [frontier,(compact n t).isClosed.closure_eq]
    refine ⟨⟨hf.1.1,box_mem.mpr (fun i => ?_)⟩,?_⟩
    · have h := box_mem.mp hv i
      change -t ≤ v i ∧ v i ≤ t
      dsimp at h
      grind
    · rw [body,interior_prod_eq]
      rintro ⟨hint,_⟩
      apply hf.2
      rw [prism,interior_prod_eq,interior_Icc]
      exact ⟨hint,by change -t < 0 ∧ 0 < t; grind⟩
  · rw [body,interior_prod_eq]
    refine ⟨hi.1,box_int.mpr (fun i => ?_)⟩
    have := box_mem.mp hv i
    change -t < -v i ∧ -v i < t
    grind

abbrev dim (n : ℕ) : ℝ := n+2

private lemma normalized {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
    (ν : Measure X) [ν.IsAddHaarMeasure] :
    ∃ c : ℝ, 0 < c ∧ ∀ s : Set X,
      μH[(Module.finrank ℝ X : ℝ)] s = ENNReal.ofReal c * ν s := by
  let H : Measure X := μH[(Module.finrank ℝ X : ℝ)]
  let c := H.addHaarScalarFactor ν
  refine ⟨(c:ℝ),Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure H ν,?_⟩
  intro s
  change H s = _
  have h := Measure.isAddLeftInvariant_eq_smul H ν
  conv_lhs => rw [h]
  simp [c,Measure.smul_apply]

private lemma wall_norm (n) : ∃ c : ℝ, 0 < c ∧ ∀ s : Set (WallPar n),
    μH[dim n] s = ENNReal.ofReal c * volume s := by
  let : (volume : Measure (WallPar n)).IsAddHaarMeasure := by
    change ((volume : Measure ℝ).prod (volume : Measure (U (n+1)))).IsAddHaarMeasure
    infer_instance
  have h : (Module.finrank ℝ (WallPar n) : ℝ) = dim n := by
    simp [WallPar,U,dim,Module.finrank_prod]; ring
  simpa only [h] using normalized (volume : Measure (WallPar n))

private lemma cap_norm (n) : ∃ c : ℝ, 0 < c ∧ ∀ s : Set (CapPar n),
    μH[dim n] s = ENNReal.ofReal c * volume s := by
  let : (volume : Measure (U n)).IsAddHaarMeasure := MeasureTheory.isAddHaarMeasure_volume_pi (Fin n)
  let : (volume : Measure (CapPar n)).IsAddHaarMeasure := by
    change ((volume : Measure Plane).prod (volume : Measure (U n))).IsAddHaarMeasure
    infer_instance
  have h : (Module.finrank ℝ (CapPar n) : ℝ) = dim n := by
    simp [CapPar,Plane,U,dim,Module.finrank_prod]; ring
  simpa only [h] using normalized (volume : Measure (CapPar n))

private lemma boxProduct {X : Type*} [MeasureSpace X] (s : Set X) (n) (t : ℝ) :
    volume (s ×ˢ box n t) = volume s * ENNReal.ofReal (2*t)^n := by
  change (volume.prod volume) _ = _
  rw [Measure.prod_prod,box_volume]

private lemma capPatch_area : volume capPatch = ENNReal.ofReal (1/16) := by
  change ((volume : Measure ℝ).prod volume) _ = _
  rw [capPatch,Measure.prod_prod,Real.volume_Icc,Real.volume_Icc,← ENNReal.ofReal_mul (by norm_num)]
  norm_num

theorem bounds (n) : ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∀ t : ℝ, 0 < t →
    ENNReal.ofReal (A*(2*t)^n) ≤ μH[dim n] (plus (body n t)) ∧
    0 < μH[dim n] (minus (body n t)) ∧
    μH[dim n] (minus (body n t)) ≤ ENNReal.ofReal (B*(2*t)^(n+1)) := by
  obtain ⟨a,ha,hc⟩ := cap_norm n
  obtain ⟨b,hb,hw⟩ := wall_norm n
  refine ⟨a*(1/16),9*b,by positivity,by positivity,?_⟩
  intro t ht
  have hd : 0 ≤ dim n := by dsimp [dim]; positivity
  constructor
  · have h := measure_mono (μ := μH[dim n]) (cap_plus (n:=n) ht)
    rw [(cp_iso _ _).hausdorffMeasure_image (Or.inl hd),hc,caps,boxProduct,capPatch_area] at h
    rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul ha.le,ENNReal.ofReal_pow (by positivity)]
    simpa only [mul_assoc] using h
  constructor
  · have h := measure_mono (μ := μH[dim n]) (side_minus (n:=n) ht)
    rw [(wl_iso n).hausdorffMeasure_image (Or.inl hd),hw,mins,boxProduct,Real.volume_Icc] at h
    apply lt_of_lt_of_le _ h
    refine ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hb).ne' ?_
    refine (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (by norm_num)).ne' ?_).ne'
    exact pow_ne_zero _ (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  · have h1 := measure_union_le (μ := μH[dim n]) (wl '' walls n t ∪ wb '' walls n t) (wd '' walls n t)
    have h2 := measure_union_le (μ := μH[dim n]) (wl '' walls n t) (wb '' walls n t)
    have h := (measure_mono (μ := μH[dim n]) (minus_wall (n:=n) t)).trans
      (h1.trans (add_le_add_left h2 _))
    rw [(wl_iso n).hausdorffMeasure_image (Or.inl hd),(wb_iso n).hausdorffMeasure_image (Or.inl hd),
      (wd_iso n).hausdorffMeasure_image (Or.inl hd),hw,walls,boxProduct,Real.volume_Icc] at h
    apply h.trans_eq
    rw [show (2:ℝ)-(-1)=3 by norm_num,← ENNReal.ofReal_pow (by positivity),
      ← ENNReal.ofReal_mul (by norm_num),← ENNReal.ofReal_mul hb.le,
      ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    ring

theorem unbounded (n) (r : ℝ) (hr : 0 ≤ r) :
    ∃ t : ℝ, 0 < t ∧ 0 < μH[dim n] (minus (body n t)) ∧
      ENNReal.ofReal r * μH[dim n] (minus (body n t)) < μH[dim n] (plus (body n t)) := by
  obtain ⟨a,b,ha,hb,h⟩ := bounds n
  let t := a/(4*b*(r+1))
  have ht : 0 < t := by dsimp [t]; positivity
  obtain ⟨hp,hm,hu⟩ := h t ht
  refine ⟨t,ht,hm,lt_of_lt_of_le (lt_of_le_of_lt (mul_le_mul_right hu _) ?_) hp⟩
  rw [← ENNReal.ofReal_mul hr]
  apply (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2
  rw [pow_succ]
  have hcut : r*b*(2*t) < a := by
    dsimp [t]
    have den : 0 < 4*b*(r+1) := by positivity
    field_simp
    nlinarith [mul_pos ha hb,mul_nonneg (mul_nonneg ha.le hb.le) hr]
  nlinarith only [mul_lt_mul_of_pos_right hcut (show 0 < (2*t)^n by positivity)]

private def capBox (n) (t : ℝ) : Set (CapPar n) := triangle ×ˢ box n t

theorem frontier_finite (n) (t : ℝ) : μH[dim n] (frontier (body n t)) ≠ ⊤ := by
  let sides := wl '' walls n t ∪ wb '' walls n t ∪ wd '' walls n t
  let faces (i : Fin (n+1)) := cp i t '' capBox n t ∪ cp i (-t) '' capBox n t
  have sub : frontier (body n t) ⊆ sides ∪ ⋃ i, faces i := by
    rintro ⟨⟨x,y⟩,v⟩ hf
    rw [frontier,(compact n t).isClosed.closure_eq] at hf
    obtain ⟨⟨hxy,hv⟩,hn⟩ := hf
    rw [body,interior_prod_eq] at hn
    by_cases h : (x,y) ∈ interior triangle
    · right
      have hv' : v ∉ interior (box (n+1) t) := fun hh => hn ⟨h,hh⟩
      rw [box_int] at hv'
      push Not at hv'
      obtain ⟨i,hi⟩ := hv'
      have hvi := box_mem.mp hv i
      have he : v i = t ∨ v i = -t := by grind
      apply Set.mem_iUnion.mpr
      refine ⟨i,?_⟩
      have hpar : ((x,y),i.removeNth v) ∈ capBox n t :=
        ⟨hxy,box_mem.mpr (fun j => box_mem.mp hv (i.succAbove j))⟩
      rcases he with he|he
      · left; exact ⟨_,hpar,by simp [cp,←he]⟩
      · right; exact ⟨_,hpar,by simp [cp,←he]⟩
    · left
      have hb := bottomHeight hxy
      rcases tri_boundary hxy h with he|he|he
      · subst x; exact Or.inl (Or.inl ⟨(y,v),⟨⟨hxy.2.1,hb.2⟩,hv⟩,rfl⟩)
      · subst y; exact Or.inl (Or.inr ⟨(x,v),⟨⟨hxy.1,hb.1⟩,hv⟩,rfl⟩)
      · exact Or.inr ⟨(x,v),⟨⟨hxy.1,hb.1⟩,hv⟩,by simp [wd]; linarith⟩
  obtain ⟨a,_,ha⟩ := cap_norm n
  obtain ⟨b,_,hb⟩ := wall_norm n
  have hd : 0 ≤ dim n := by dsimp [dim]; positivity
  have hwall : μH[dim n] (walls n t) ≠ ⊤ := by
    rw [hb]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (isCompact_Icc.prod (box_compact ..)).measure_ne_top
  have hcap : μH[dim n] (capBox n t) ≠ ⊤ := by
    rw [ha]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (triangle_compact.prod (box_compact ..)).measure_ne_top
  apply ne_top_of_le_ne_top _ (measure_mono sub)
  apply measure_union_ne_top
  · unfold sides
    repeat' apply measure_union_ne_top
    · simpa [(wl_iso n).hausdorffMeasure_image (Or.inl hd)] using hwall
    · simpa [(wb_iso n).hausdorffMeasure_image (Or.inl hd)] using hwall
    · simpa [(wd_iso n).hausdorffMeasure_image (Or.inl hd)] using hwall
  · apply ne_top_of_le_ne_top _ (measure_iUnion_le _)
    rw [tsum_fintype]
    apply ENNReal.sum_ne_top.mpr
    intro i _
    apply measure_union_ne_top
    · simpa [(cp_iso i t).hausdorffMeasure_image (Or.inl hd)] using hcap
    · simpa [(cp_iso i (-t)).hausdorffMeasure_image (Or.inl hd)] using hcap

private def sym (n) : W n ≃ᵐ W n := cycle.prodCongr (MeasurableEquiv.neg _)
private def linearSym (n) : W n →L[ℝ] W n where
  toFun p := ((p.1.2,-(p.1.2+p.1.1)),-p.2)
  map_add' p q := by ext <;> simp <;> ring
  map_smul' a p := by ext <;> simp; ring
  cont := by fun_prop

theorem moment (n) (t : ℝ) : (∫ p in body n t, p) = 0 := by
  have mp : MeasurePreserving (sym n) volume volume :=
    cycle_preserves.prod (Measure.measurePreserving_neg (volume : Measure (U (n+1))))
  have pre : sym n ⁻¹' body n t = body n t := by
    ext p
    rcases p with ⟨⟨x,y⟩,v⟩
    change ((-1 ≤ y ∧ -1 ≤ -(y+x) ∧ y + -(y+x) ≤ 1) ∧ -v ∈ box (n+1) t) ↔
      ((-1 ≤ x ∧ -1 ≤ y ∧ x+y ≤ 1) ∧ v ∈ box (n+1) t)
    simp only [box_mem,Pi.neg_apply]
    grind
  have hs := mp.setIntegral_preimage_emb (sym n).measurableEmbedding (fun p => p) (body n t)
  rw [pre] at hs
  have hi : IntegrableOn (fun p : W n => p) (body n t) :=
    continuous_id.continuousOn.integrableOn_compact (compact n t)
  change (∫ p in body n t, linearSym n p) = ∫ p in body n t, p at hs
  rw [(linearSym n).integral_comp_comm hi] at hs
  generalize (∫ p in body n t, p) = v at hs ⊢
  obtain ⟨⟨x,y⟩,v⟩ := v
  change ((y,-(y+x)),-v) = ((x,y),v) at hs
  have hx : y=x := congrArg (fun p : W n => p.1.1) hs
  have hy : -(y+x)=y := congrArg (fun p : W n => p.1.2) hs
  ext i
  · change x=0; linarith
  · change y=0; linarith
  · have hv : -v i=v i := congrArg (fun p : W n => p.2 i) hs
    change v i=0
    linarith

end
end TriangleSurface.Wide

namespace TriangleSurface.Wide
open Set MeasureTheory
open scoped ENNReal NNReal
noncomputable section

abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin (n+3))
variable {n : ℕ}

private def euclid (n : ℕ) : W n ≃L[ℝ] E n :=
  ContinuousLinearEquiv.ofFinrankEq (by simp [W,Plane,U,E,Module.finrank_prod]; omega)

private theorem mapped_frontier (e : (W n) ≃L[ℝ] (E n)) (s : Set (W n)) :
    e '' frontier s = frontier (e '' s) := e.toHomeomorph.image_frontier s

private theorem mapped_interior (e : (W n) ≃L[ℝ] (E n)) (s : Set (W n)) :
    e '' interior s = interior (e '' s) := e.toHomeomorph.image_interior s

private theorem plus_image (e : (W n) ≃L[ℝ] (E n)) (s : Set (W n)) :
    plus (e '' s) = e '' plus s := by
  ext y
  obtain ⟨x,rfl⟩ := e.surjective y
  change (e x ∈ frontier (e '' s) ∧ -(e x) ∉ e '' s) ↔ e x ∈ e '' plus s
  rw [← mapped_frontier,← e.map_neg x]
  simp only [e.injective.mem_set_image]
  rfl

private theorem minus_image (e : (W n) ≃L[ℝ] (E n)) (s : Set (W n)) :
    minus (e '' s) = e '' minus s := by
  ext y
  obtain ⟨x,rfl⟩ := e.surjective y
  change (e x ∈ frontier (e '' s) ∧ -(e x) ∈ interior (e '' s)) ↔ e x ∈ e '' minus s
  rw [← mapped_frontier,← mapped_interior,← e.map_neg x]
  simp only [e.injective.mem_set_image]
  rfl

private theorem transported_moment (e : (W n) ≃L[ℝ] (E n)) (t : ℝ) :
    (∫ p in e '' body n t, p) = 0 := by
  let : (volume : Measure (U (n+1))).IsAddHaarMeasure :=
    MeasureTheory.isAddHaarMeasure_volume_pi (Fin (n+1))
  let : (volume : Measure (W n)).IsAddHaarMeasure := by
    change ((volume : Measure Plane).prod (volume : Measure (U (n+1)))).IsAddHaarMeasure
    infer_instance
  obtain ⟨c,_,hc⟩ := e.symm.toLinearEquiv.toLinearMap.exists_map_addHaar_eq_smul_addHaar
    volume volume e.symm.surjective
  have mapEq : Measure.map e.symm volume = c • volume := hc
  have ch := e.symm.toHomeomorph.isClosedEmbedding.setIntegral_map (μ := volume)
    (f := fun q : (W n) => e q) (body n t)
  change (∫ q in body n t, e q ∂Measure.map e.symm volume) =
    ∫ p in e.symm ⁻¹' body n t, e (e.symm p) at ch
  rw [mapEq] at ch
  simp only [e.apply_symm_apply,Measure.restrict_smul,integral_smul_measure] at ch
  have hi : IntegrableOn (fun p : (W n) => p) (body n t) :=
    continuous_id.continuousOn.integrableOn_compact (compact n t)
  have hzero := e.toContinuousLinearMap.integral_comp_comm hi
  change (∫ q in body n t, e q) = e (∫ q in body n t, q) at hzero
  rw [moment,map_zero] at hzero
  rw [hzero,smul_zero] at ch
  simpa only [e.image_eq_preimage_symm] using ch.symm

private theorem upper (e : (W n) ≃L[ℝ] (E n)) (s : Set (W n)) :
    μH[dim n] (e '' s) ≤ (‖e.toContinuousLinearMap‖₊ : ℝ≥0∞)^(n+2) * μH[dim n] s := by
  have h := e.toContinuousLinearMap.lipschitz.hausdorffMeasure_image_le
    (d := dim n) (by dsimp [dim]; positivity) s
  change μH[dim n] (e '' s) ≤ (‖e.toContinuousLinearMap‖₊ : ℝ≥0∞)^(dim n) * μH[dim n] s at h
  simpa only [dim,←Nat.cast_ofNat (R := ℝ) (n := 2),←Nat.cast_add,ENNReal.rpow_natCast] using h

private theorem lower (e : (W n) ≃L[ℝ] (E n)) (s : Set (W n)) :
    μH[dim n] s ≤ (‖e.symm.toContinuousLinearMap‖₊ : ℝ≥0∞)^(n+2) * μH[dim n] (e '' s) := by
  have h := e.symm.toContinuousLinearMap.lipschitz.hausdorffMeasure_image_le (d := dim n)
    (by dsimp [dim]; positivity) (e '' s)
  change μH[dim n] (e.symm '' (e '' s)) ≤ _ at h
  simpa only [Set.image_image,e.symm_apply_apply,Set.image_id',dim,←Nat.cast_ofNat (R := ℝ) (n := 2),←Nat.cast_add,ENNReal.rpow_natCast] using h

/-- For every bound, a full-dimensional compact convex body in every Euclidean dimension at least three,
with volume centroid zero and positive interior-reflected boundary area, exceeds the bound. -/
theorem unbounded_euclidean (n : ℕ) (r : ℝ) :
    ∃ C : Set (E n), IsCompact C ∧ Convex ℝ C ∧ (0 : (E n)) ∈ interior C ∧
      (∫ x in C, x) = 0 ∧ 0 < (μH[dim n] (minus C)).toReal ∧
      r < (μH[dim n] (plus C)).toReal / (μH[dim n] (minus C)).toReal := by
  let e := euclid n
  let a : ℝ≥0 := ‖e.toContinuousLinearMap‖₊
  let b : ℝ≥0 := ‖e.symm.toContinuousLinearMap‖₊
  let R := (b:ℝ)^(n+2)*max r 0*(a:ℝ)^(n+2)
  obtain ⟨t,ht,hm,hs⟩ := unbounded n R (by dsimp [R]; positivity)
  let C := e '' body n t
  have hplus : μH[dim n] (plus (body n t)) ≤ (b:ℝ≥0∞)^(n+2)*μH[dim n] (plus C) := by
    simpa only [C,plus_image] using lower e (plus (body n t))
  have hminus : μH[dim n] (minus C) ≤ (a:ℝ≥0∞)^(n+2)*μH[dim n] (minus (body n t)) := by
    simpa only [C,minus_image] using upper e (minus (body n t))
  have hml : μH[dim n] (minus (body n t)) ≤ (b:ℝ≥0∞)^(n+2)*μH[dim n] (minus C) := by
    simpa only [C,minus_image] using lower e (minus (body n t))
  have pos : 0 < μH[dim n] (minus C) := by
    by_contra! h
    rw [nonpos_iff_eq_zero.mp h,mul_zero] at hml
    exact hm.not_ge hml
  have finC : μH[dim n] (frontier C) ≠ ⊤ := by
    change μH[dim n] (frontier (e '' body n t)) ≠ ⊤
    rw [← mapped_frontier]
    apply ne_top_of_le_ne_top _ (upper e (frontier (body n t)))
    exact ENNReal.mul_ne_top (by finiteness) (frontier_finite n t)
  have fm := ne_top_of_le_ne_top finC (measure_mono (μ := μH[dim n])
    (show minus C ⊆ frontier C from fun _ h => h.1))
  have fp := ne_top_of_le_ne_top finC (measure_mono (μ := μH[dim n])
    (show plus C ⊆ frontier C from fun _ h => h.1))
  have gap : ENNReal.ofReal (max r 0) * μH[dim n] (minus C) < μH[dim n] (plus C) := by
    by_contra! h
    apply hs.not_ge
    calc
      μH[dim n] (plus (body n t)) ≤ (b:ℝ≥0∞)^(n+2) * μH[dim n] (plus C) := hplus
      _ ≤ (b:ℝ≥0∞)^(n+2) * (ENNReal.ofReal (max r 0) *
          ((a:ℝ≥0∞)^(n+2) * μH[dim n] (minus (body n t)))) := by
        gcongr
        exact h.trans (by gcongr)
      _ = ENNReal.ofReal R * μH[dim n] (minus (body n t)) := by
        dsimp [R]
        rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_pow (by positivity),ENNReal.ofReal_pow (by positivity)]
        simp only [ENNReal.ofReal_coe_nnreal,mul_assoc]
  have hreal := (ENNReal.toReal_lt_toReal (ENNReal.mul_ne_top ENNReal.ofReal_ne_top fm) fp).mpr gap
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (le_max_right ..)] at hreal
  have dm : 0 < (μH[dim n] (minus C)).toReal := ENNReal.toReal_pos pos.ne' fm
  refine ⟨C,(compact n t).image e.continuous,(convex n t).linear_image e.toLinearEquiv.toLinearMap,
    ?_,transported_moment e t,dm,(le_max_left r 0).trans_lt ((lt_div_iff₀ dm).mpr hreal)⟩
  change (0 : (E n)) ∈ interior (e '' body n t)
  rw [← mapped_interior]
  exact ⟨0,zero_int ht,map_zero e⟩

end
end TriangleSurface.Wide


namespace Bacher.PlanarHeptagon

noncomputable section

/-! The exact moment cancellation and limiting length quotient of the seven-vertex examples. -/

def height (h k w : ℝ) : ℝ := 4*(k-h)/(3*(k+h)^2*h*w^2)+2*h*w/3

theorem moment_cancellation {h k w : ℝ} (hh : 0<h) (hk : h<k) (hw : 0<w) :
    -(h*w^2*(height h k w-2*h*w/3))+
      (∫ u in (0:ℝ)..(2/(k+h)), ((1-h*u)^2-(1-k*u)^2))=0 := by
  let P (u : ℝ) := (k-h)*u^2+(h^2-k^2)*u^3/3
  have d (u : ℝ) : HasDerivAt P ((1-h*u)^2-(1-k*u)^2) u := by
    let i := hasDerivAt_id u
    dsimp [P]
    convert! (((i.pow 2).const_mul (k-h)).add
      (((i.pow 3).const_mul (h^2-k^2)).div_const 3)) using 1
    simp [id]
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ => d x) (Continuous.intervalIntegrable (by fun_prop) _ _)]
  dsimp [height,P]
  have hsum : 0<k+h := by linarith
  field_simp
  ring

def lengthRatio (n : ℝ) : ℝ :=
  let A := Real.sqrt (n^4+1)
  let B := Real.sqrt (n^4+n^2)
  ((1/n^2+2/(n+1))*A+(2/(n+1)-1/n)*B)/(1+B/n)

theorem ratio_lower_estimate {n : ℝ} (hn : 2≤n) : 3-9/n < lengthRatio n := by
  have hn0 : 0<n := by linarith
  let A := Real.sqrt (n^4+1)
  let B := Real.sqrt (n^4+n^2)
  have hA : n^2≤A := by
    dsimp [A]
    rw [Real.le_sqrt (by positivity) (by positivity)]
    nlinarith [sq_nonneg n]
  have hB : n^2≤B := by
    dsimp [B]
    rw [Real.le_sqrt (by positivity) (by positivity)]
    nlinarith [sq_nonneg n]
  have hB' : B≤n^2+1 := by
    dsimp [B]
    rw [Real.sqrt_le_iff]
    constructor <;> nlinarith [sq_nonneg n]
  have hδ : 0 ≤ 2/(n+1)-1/n := by
    rw [sub_nonneg,div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  have hp : 0 ≤ 1/n^2+2/(n+1) := by positivity
  have hnum := add_le_add (mul_le_mul_of_nonneg_left hA hp) (mul_le_mul_of_nonneg_left hB hδ)
  have heq : (1/n^2+2/(n+1))*n^2+(2/(n+1)-1/n)*n^2=3*n-3+4/(n+1) := by
    field_simp
    ring
  rw [heq] at hnum
  have hden : 0<1+B/n := by dsimp [B]; positivity
  have hden' : 1+B/n≤1+n+1/n := by
    have h₁ := div_le_div_of_nonneg_right hB' hn0.le
    have h₂ : (n^2+1)/n=n+1/n := by
      field_simp
    rw [h₂] at h₁
    linarith
  change 3-9/n < ((1/n^2+2/(n+1))*A+(2/(n+1)-1/n)*B)/(1+B/n)
  apply (lt_div_iff₀ hden).mpr
  by_cases hpos : 0≤3-9/n
  · have h₀ := mul_le_mul_of_nonneg_left hden' hpos
    have hh : (3-9/n)*(1+n+1/n) < 3*n-3 := by
      field_simp
      nlinarith [sq_nonneg n]
    linarith [show 0<4/(n+1) by positivity]
  · have hneg := mul_neg_of_neg_of_pos (lt_of_not_ge hpos) hden
    linarith [show 0<4/(n+1) by positivity]

theorem arbitrarily_close_from_below {r : ℝ} (hr : r<3) :
    ∃ n : ℕ, 2≤n ∧ r<lengthRatio n := by
  obtain ⟨n,hn⟩ := exists_nat_gt (max 2 (9/(3-r)))
  have h₁ : (2:ℝ)<n := lt_of_le_of_lt (le_max_left ..) hn
  have h₂ : 9/(3-r)<n := lt_of_le_of_lt (le_max_right ..) hn
  have hn0 : 0<(n:ℝ) := by linarith
  have hh := (div_lt_iff₀ (sub_pos.mpr hr)).mp h₂
  refine ⟨n,by exact_mod_cast h₁.le,lt_trans ?_ (ratio_lower_estimate h₁.le)⟩
  have hdiv : 9/(n:ℝ)<3-r := (div_lt_iff₀ hn0).mpr (by nlinarith)
  linarith

end
end Bacher.PlanarHeptagon

/-! Exact weighted areas and component aggregation in the planar reflection proof. -/

namespace Bacher.PlanarWingMoments

open Set MeasureTheory

theorem affine_product_integral (c a u b l : ℝ) :
    (∫ x in (0:ℝ)..l, (c+a*x)*(u+b*x)) =
      c*u*l+(c*b+a*u)*l^2/2+a*b*l^3/3 := by
  let P (x : ℝ) := c*u*x+(c*b+a*u)*x^2/2+a*b*x^3/3
  have hP (x : ℝ) : HasDerivAt P ((c+a*x)*(u+b*x)) x := by
    let i := hasDerivAt_id x
    dsimp [P]
    convert! (((i.const_mul (c*u)).add (((i.pow 2).const_mul (c*b+a*u)).div_const 2)).add
      (((i.pow 3).const_mul (a*b)).div_const 3)) using 1
    simp [id]
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ => hP x) (Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp [P]

/-- A wing of concave width at least zero at its tip contains the chord triangle.
The moment estimate retains the x-weight. -/
theorem right_wing_moment {W : ℝ → ℝ} {c p : ℝ} (hc : 0 ≤ c) (hp : 0 < p)
    (hcv : ConcaveOn ℝ (Icc 0 p) W) (hcont : ContinuousOn W (Icc 0 p)) (hend : 0 ≤ W p) :
    W 0*p*(c+p/3)/2 ≤ ∫ x in (0:ℝ)..p, (c+x)*W x := by
  have chord (x : ℝ) (hx : x ∈ Icc 0 p) : W 0+(-W 0/p)*x ≤ W x := by
    obtain ⟨ha,hb⟩ := hx
    rcases ha.eq_or_lt with e|ha
    · simp [←e]
    rcases hb.eq_or_lt with e|hb
    · subst x
      simpa [div_mul_cancel₀ _ hp.ne'] using hend
    have h := hcv.slope_anti_adjacent (x := (0:ℝ)) (y := x) (z := p)
      (by exact ⟨le_rfl,hp.le⟩) (by exact ⟨hp.le,le_rfl⟩) ha hb
    rw [div_le_div_iff₀ (sub_pos.mpr hb) (sub_pos.mpr ha)] at h
    apply le_of_mul_le_mul_right (a := p) _ hp
    field_simp
    nlinarith [mul_nonneg hend ha.le]
  have hi := intervalIntegral.integral_mono_on (μ := volume) hp.le
    (Continuous.intervalIntegrable (show Continuous (fun x : ℝ => (c+1*x)*(W 0+(-W 0/p)*x)) by
      fun_prop) 0 p)
    (ContinuousOn.intervalIntegrable_of_Icc hp.le
      (show ContinuousOn (fun x : ℝ => (c+x)*W x) (Icc 0 p) from
        (continuous_const.add continuous_id).continuousOn.mul hcont))
    (fun x hx => by simpa using mul_le_mul_of_nonneg_left (chord x hx) (add_nonneg hc hx.1))
  rw [affine_product_integral] at hi
  convert hi using 1
  field_simp
  ring

/-- One mismatch interval contributes at most this to the absolute negative moment. -/
noncomputable def componentMoment (c l : ℝ) := c*l^2/2-l^3/6

theorem component_bound {w : ℝ → ℝ} {c l : ℝ} (hl : 0 ≤ l) (hlc : l ≤ c)
    (hcont : ContinuousOn w (Icc 0 l)) (hw : ∀ x ∈ Icc 0 l, w x ≤ l-x) :
    (∫ x in (0:ℝ)..l, (c-x)*w x) ≤ componentMoment c l := by
  have hi := intervalIntegral.integral_mono_on (μ := volume) hl
    (ContinuousOn.intervalIntegrable_of_Icc hl
      (show ContinuousOn (fun x : ℝ => (c-x)*w x) (Icc 0 l) from
       (continuous_const.sub continuous_id).continuousOn.mul hcont))
    (Continuous.intervalIntegrable (show Continuous (fun x : ℝ => (c+(-1)*x)*(l+(-1)*x)) by
      fun_prop) 0 l)
    (fun x hx => by simpa [sub_eq_add_neg] using
      mul_le_mul_of_nonneg_left (hw x hx) (sub_nonneg.mpr (hx.2.trans hlc)))
  rw [affine_product_integral] at hi
  convert hi using 1
  unfold componentMoment
  ring

theorem component_superadditive {c a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : a+b ≤ c) :
    componentMoment c a+componentMoment c b ≤ componentMoment c (a+b) := by
  unfold componentMoment
  nlinarith [mul_nonneg (mul_nonneg ha hb) (show 0 ≤ c-(a+b)/2 by linarith)]

end Bacher.PlanarWingMoments

namespace Bacher.HeptagonBody

open Set MeasureTheory

noncomputable section

abbrev Plane := ℝ × ℝ

structure Shape where
  k : ℝ
  m : ℝ
  w : ℝ
  hk : 1 < k
  hw : 0 < w
  hwm : w < m

namespace Shape

variable (s : Shape)

def height := s.m+1
def wing := 2/(s.k+1)
def mid := 1/s.k
def upper (x : ℝ) := min (s.height-s.w) (s.height-|x|)
def lower (x : ℝ) := max (|x|-s.height) (s.k*(|x|-s.m)-1)

def body : Set Plane := {p | s.lower p.1 ≤ p.2 ∧ p.2 ≤ s.upper p.1}
def exterior : Set Plane := {p ∈ frontier s.body | -p ∉ s.body}
def inner : Set Plane := {p ∈ frontier s.body | -p ∈ interior s.body}

theorem upper_cont : Continuous s.upper := by unfold upper; fun_prop
theorem lower_cont : Continuous s.lower := by unfold lower; fun_prop

theorem closed_body : IsClosed s.body :=
  (isClosed_le (s.lower_cont.comp continuous_fst) continuous_snd).inter
    (isClosed_le continuous_snd (s.upper_cont.comp continuous_fst))

theorem interior_iff (x y : ℝ) :
    (x,y) ∈ interior s.body ↔ s.lower x < y ∧ y < s.upper x := by
  constructor
  · intro h
    obtain ⟨e,he,hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h)
    have hv (z : ℝ) (hz : |z|<e) : (x,y+z)∈s.body := by
      apply hball
      rw [Metric.mem_ball,Prod.dist_eq,Real.dist_eq,Real.dist_eq]
      simp [show y+z-y=z by ring,hz]
    have h₁ := (hv (e/2) (by rw [abs_of_pos (by positivity)]; linarith)).2
    have h₂ := (hv (-e/2) (by rw [abs_of_neg (by linarith)]; linarith)).1
    exact ⟨by dsimp at h₂; linarith, by dsimp at h₁; linarith⟩
  · intro h
    have op : IsOpen {p : Plane | s.lower p.1<p.2 ∧ p.2< s.upper p.1} :=
      (isOpen_lt (s.lower_cont.comp continuous_fst) continuous_snd).inter
        (isOpen_lt continuous_snd (s.upper_cont.comp continuous_fst))
    apply op.subset_interior_iff.mpr _ h
    exact fun _ hp => ⟨hp.1.le,hp.2.le⟩

theorem frontier_iff (x y : ℝ) :
    (x,y)∈frontier s.body ↔
      (s.lower x≤y ∧ y≤ s.upper x) ∧ (y=s.lower x ∨ y=s.upper x) := by
  rw [frontier,s.closed_body.closure_eq]
  change (s.lower x ≤ y ∧ y ≤ s.upper x) ∧ (x,y)∉interior s.body ↔ _
  rw [s.interior_iff]
  grind

theorem upper_neg (x : ℝ) : s.upper (-x)=s.upper x := by simp [upper]
theorem lower_neg (x : ℝ) : s.lower (-x)=s.lower x := by simp [lower]

theorem reflection_inner (x y : ℝ) :
    (x,y)∈s.inner ↔ (x,y)∈frontier s.body ∧ s.lower x < -y ∧ -y < s.upper x := by
  change ((x,y)∈frontier s.body ∧ (-x,-y)∈interior s.body) ↔ _
  rw [s.interior_iff,s.upper_neg,s.lower_neg]

theorem reflection_exterior (x y : ℝ) :
    (x,y)∈s.exterior ↔ (x,y)∈frontier s.body ∧ (-y< s.lower x ∨ s.upper x < -y) := by
  change ((x,y)∈frontier s.body ∧ ¬(s.lower (-x)≤ -y ∧ -y≤ s.upper (-x))) ↔ _
  rw [s.upper_neg,s.lower_neg]
  grind

theorem mid_pos : 0< s.mid := by unfold mid; have := s.hk; positivity
theorem wing_pos : 0< s.wing := by unfold wing; have := s.hk; positivity
theorem mid_lt_wing : s.mid< s.wing := by
  have hk := s.hk
  unfold mid wing
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  linarith
theorem wing_lt_one : s.wing<1 := by
  have hk := s.hk
  unfold wing
  rw [div_lt_one (by positivity)]
  linarith

theorem wing_identity : (s.k+1)*s.wing=2 := by
  unfold wing
  have h : s.k+1 ≠ 0 := by linarith [s.hk]
  field_simp

theorem mid_identity : s.k*s.mid=1 := by
  unfold mid
  apply mul_one_div_cancel
  linarith [s.hk]

theorem upper_central {x : ℝ} (hx : |x|≤ s.w) : s.upper x=s.height-s.w :=
  min_eq_left (by linarith)
theorem upper_outer {x : ℝ} (hx : s.w≤|x|) : s.upper x=s.height-|x| :=
  min_eq_right (by linarith)
theorem lower_central {x : ℝ} (hx : |x|≤ s.m) : s.lower x=|x|-s.height := by
  apply max_eq_left
  unfold height
  nlinarith [mul_nonneg (sub_nonneg.mpr s.hk.le) (sub_nonneg.mpr hx)]
theorem lower_outer {x : ℝ} (hx : s.m≤|x|) : s.lower x=s.k*(|x|-s.m)-1 := by
  apply max_eq_right
  unfold height
  nlinarith [mul_nonneg (sub_nonneg.mpr s.hk.le) (sub_nonneg.mpr hx)]

theorem slice_nonempty (x : ℝ) : s.lower x ≤ s.upper x ↔ |x| ≤ s.m+s.wing := by
  rcases le_or_gt |x| s.m with hm|hm
  · rw [s.lower_central hm]
    have hw := s.wing_pos
    have hm' := s.hwm
    unfold upper height
    rw [le_min_iff]
    constructor <;> intro h
    · linarith
    · constructor <;> linarith
  · rw [s.upper_outer (s.hwm.le.trans hm.le),s.lower_outer hm.le]
    have hk : 0< s.k+1 := by linarith [s.hk]
    have h := s.wing_identity
    have scale := (mul_le_mul_iff_right₀ hk (b := |x|-s.m) (c := s.wing))
    unfold height
    constructor
    · intro w
      have := scale.mp (by nlinarith only [h,w])
      linarith
    · intro w
      have := scale.mpr (by linarith)
      nlinarith only [this,h]

theorem upper_pos {x : ℝ} (hx : |x|≤ s.m+s.wing) : 0< s.upper x := by
  unfold upper height
  rw [lt_min_iff]
  constructor <;> linarith [s.hwm,s.wing_lt_one]

theorem gap_below (x : ℝ) : s.upper x+s.lower x<0 ↔ |x|< s.w := by
  rcases lt_or_ge |x| s.w with hw|hw
  · rw [s.upper_central hw.le,s.lower_central (hw.le.trans s.hwm.le)]
    constructor <;> intro h <;> linarith
  · rw [s.upper_outer hw]
    rcases le_or_gt |x| s.m with hm|hm
    · rw [s.lower_central hm]
      constructor <;> intro h <;> linarith
    · rw [s.lower_outer hm.le]
      unfold height
      have H := mul_pos (sub_pos.mpr s.hk) (sub_pos.mpr hm)
      constructor <;> intro h <;> nlinarith

theorem gap_above (x : ℝ) : 0< s.upper x+s.lower x ↔ s.m< |x| := by
  rcases le_or_gt |x| s.m with hm|hm
  · rw [s.lower_central hm]
    have h := min_le_right (s.height-s.w) (s.height-|x|)
    change 0 < min (s.height-s.w) (s.height-|x|)+(|x|-s.height) ↔ _
    constructor <;> intro w <;> linarith
  · rw [s.upper_outer (s.hwm.le.trans hm.le),s.lower_outer hm.le]
    unfold height
    have H := mul_pos (sub_pos.mpr s.hk) (sub_pos.mpr hm)
    constructor <;> intro w <;> nlinarith

theorem lower_negative_outer {x : ℝ} (hm : s.m≤|x|) :
    s.lower x<0 ↔ |x|< s.m+s.mid := by
  rw [s.lower_outer hm]
  have hk : 0< s.k := by linarith [s.hk]
  have id := s.mid_identity
  have scale := mul_lt_mul_iff_right₀ hk (b := |x|-s.m) (c := s.mid)
  constructor
  · intro h
    have := scale.mp (by nlinarith only [h,id])
    linarith
  · intro h
    have := scale.mpr (by linarith)
    nlinarith only [this,id]

theorem inner_iff (x y : ℝ) : (x,y)∈s.inner ↔
    (|x|< s.w ∧ y=s.height-s.w) ∨
    (s.m< |x| ∧ |x|< s.m+s.mid ∧ y=s.k*(|x|-s.m)-1) := by
  rw [s.reflection_inner,s.frontier_iff]
  constructor
  · rintro ⟨⟨⟨hl,hu⟩,hy|hy⟩,h₁,h₂⟩
    · have hx := (s.gap_above x).mp (by linarith)
      exact Or.inr ⟨hx,(s.lower_negative_outer hx.le).mp (by linarith),
        hy.trans (s.lower_outer hx.le)⟩
    · have hx := (s.gap_below x).mp (by linarith)
      exact Or.inl ⟨hx,hy.trans (s.upper_central hx.le)⟩
  · rintro (⟨hx,hy⟩|⟨hx,hx',hy⟩)
    · have hu := s.upper_central hx.le
      have h := (s.gap_below x).mpr hx
      have p := s.upper_pos (x := x) (by linarith [s.hwm,s.wing_pos])
      grind
    · have hl := s.lower_outer hx.le
      have h := (s.gap_above x).mpr hx
      have p := (s.lower_negative_outer hx.le).mpr hx'
      grind

theorem exterior_iff (x y : ℝ) : (x,y)∈s.exterior ↔
    (|x|< s.w ∧ y=|x|-s.height) ∨
    (s.m< |x| ∧ |x|≤ s.m+s.wing ∧ y=s.height-|x|) ∨
    (s.m+s.mid< |x| ∧ |x|≤ s.m+s.wing ∧ y=s.k*(|x|-s.m)-1) := by
  rw [s.reflection_exterior,s.frontier_iff]
  have lowerPos (x : ℝ) (h : 0< s.lower x) : s.m+s.mid< |x| := by
    by_cases hm : |x|≤ s.m
    · rw [s.lower_central hm] at h
      unfold height at h
      linarith
    rw [s.lower_outer (by linarith)] at h
    have hk : 0< s.k := by linarith [s.hk]
    have := (mul_lt_mul_iff_right₀ hk (b := s.mid) (c := |x|-s.m)).mp
      (by nlinarith only [h,s.mid_identity])
    linarith
  constructor
  · rintro ⟨⟨⟨hl,hu⟩,hy|hy⟩,hout⟩
    all_goals have bound := (s.slice_nonempty x).mp (hl.trans hu)
    · rcases hout with h|h
      · have hx := lowerPos x (by linarith)
        have hm : s.m< |x| := by linarith [s.mid_pos]
        exact Or.inr (Or.inr ⟨hx,bound,hy.trans (s.lower_outer hm.le)⟩)
      · have hx := (s.gap_below x).mp (by linarith)
        exact Or.inl ⟨hx,hy.trans (s.lower_central (hx.le.trans s.hwm.le))⟩
    · rcases hout with h|h
      · have hx := (s.gap_above x).mp (by linarith)
        exact Or.inr (Or.inl ⟨hx,bound,hy.trans (s.upper_outer (s.hwm.le.trans hx.le))⟩)
      · linarith [s.upper_pos bound]
  · rintro (⟨hx,hy⟩|⟨hx,hx',hy⟩|⟨hx,hx',hy⟩)
    · have hl := s.lower_central (hx.le.trans s.hwm.le)
      have hu := s.upper_pos (x := x) (by linarith [s.hwm,s.wing_pos])
      have h := (s.gap_below x).mpr hx
      grind
    · have hu := s.upper_outer (s.hwm.le.trans hx.le)
      have h := (s.gap_above x).mpr hx
      have nn := (s.slice_nonempty x).mpr hx'
      grind
    · have hm : s.m< |x| := by linarith [s.mid_pos]
      have hk : 0< s.k := by linarith [s.hk]
      have hl := s.lower_outer hm.le
      have h := (mul_lt_mul_iff_right₀ hk (b := s.mid) (c := |x|-s.m)).mpr (by linarith)
      have hpos : 0< s.lower x := by nlinarith only [hl,h,s.mid_identity]
      have nn := (s.slice_nonempty x).mpr hx'
      grind

theorem body_constraints (x y : ℝ) : (x,y) ∈ s.body ↔
    y ≤ s.height-s.w ∧ |x|+y ≤ s.height ∧ |x|-y ≤ s.height ∧
    s.k*|x|-y ≤ s.k*s.m+1 := by
  change max _ _ ≤ y ∧ y ≤ min _ _ ↔ _
  simp only [max_le_iff,le_min_iff]
  constructor
  · rintro ⟨⟨A,B⟩,C,D⟩
    exact ⟨C,by linarith,by linarith,by nlinarith⟩
  · rintro ⟨A,B,C,D⟩
    exact ⟨⟨by linarith,by nlinarith⟩,A,by linarith⟩

theorem convex_body : Convex ℝ s.body := by
  rintro ⟨x,y⟩ h₁ ⟨u,v⟩ h₂ a b ha hb hab
  obtain ⟨A,B,C,D⟩ := (s.body_constraints x y).mp h₁
  obtain ⟨A',B',C',D'⟩ := (s.body_constraints u v).mp h₂
  change (a*x+b*u,a*y+b*v) ∈ s.body
  rw [s.body_constraints]
  have step {x y t : ℝ} (hx : x≤t) (hy : y≤t) : a*x+b*y≤t := by
    calc
      _≤a*t+b*t := add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)
      _=t := by rw [←add_mul,hab,one_mul]
  have h : |a*x+b*u|≤a*|x|+b*|u| := by
    simpa [abs_mul,abs_of_nonneg ha,abs_of_nonneg hb] using abs_add_le (a*x) (b*u)
  exact ⟨step A A',by nlinarith only [step B B',h],by nlinarith only [step C C',h],
    by nlinarith only [step D D',mul_le_mul_of_nonneg_left h (show 0≤ s.k by linarith [s.hk])]⟩

theorem compact_body : IsCompact s.body := by
  have hbox : IsCompact (Icc (-(s.m+s.wing)) (s.m+s.wing) ×ˢ Icc (-s.height) s.height) :=
    isCompact_Icc.prod isCompact_Icc
  apply hbox.of_isClosed_subset s.closed_body
  rintro ⟨x,y⟩ h
  have bound := (s.slice_nonempty x).mp (h.1.trans h.2)
  have ⟨h₁,h₂⟩ := abs_le.mp bound
  obtain ⟨A,_,C,_⟩ := (s.body_constraints x y).mp h
  exact ⟨⟨h₁,h₂⟩,⟨by linarith [abs_nonneg x],by linarith [s.hw]⟩⟩

theorem zero_interior : (0 : Plane) ∈ interior s.body := by
  change ((0:ℝ),0) ∈ interior s.body
  rw [s.interior_iff,s.upper_central (by simpa using s.hw.le),
    s.lower_central (by simpa using s.hw.le.trans s.hwm.le)]
  simp only [abs_zero,zero_sub,height]
  constructor <;> linarith [s.hw,s.hwm]
end Shape
end
end Bacher.HeptagonBody

namespace Bacher.HeptagonBody.Shape

open Set MeasureTheory

noncomputable section

private theorem slice_indicator (s : Shape) (x y : ℝ) :
    s.body.indicator Prod.snd (x,y) = (Icc (s.lower x) (s.upper x)).indicator id y := by
  classical
  by_cases h : s.lower x≤y ∧ y≤ s.upper x
  · rw [Set.indicator_of_mem (show (x,y)∈s.body from h),
      Set.indicator_of_mem (show y∈Icc (s.lower x) (s.upper x) from h)]; rfl
  · rw [Set.indicator_of_notMem (show (x,y)∉s.body from h),
      Set.indicator_of_notMem (show y∉Icc (s.lower x) (s.upper x) from h)]

theorem vertical_moment (s : Shape) :
    (∫ p in s.body, p.2) =
       ∫ x in (-(s.m+s.wing))..(s.m+s.wing), (s.upper x^2-s.lower x^2)/2 := by
  let b := s.m+s.wing
  have hb : 0≤b := by dsimp [b]; linarith [s.hw,s.hwm,s.wing_pos]
  have hs := s.closed_body.measurableSet
  have hi : IntegrableOn Prod.snd s.body :=
    continuous_snd.continuousOn.integrableOn_compact s.compact_body
  rw [← integral_indicator hs]
  change (∫ p : ℝ × ℝ, s.body.indicator Prod.snd p ∂volume.prod volume) = _
  rw [integral_prod _ (hi.integrable_indicator hs)]
  have he (x : ℝ) : (∫ y, s.body.indicator Prod.snd (x,y)) =
      (Icc (-b) b).indicator (fun x => (s.upper x^2-s.lower x^2)/2) x := by
    simp only [slice_indicator]
    rw [integral_indicator measurableSet_Icc]
    by_cases h : x∈Icc (-b) b
    · rw [indicator_of_mem h,integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le]
      · simp [id,integral_id]
      · exact (s.slice_nonempty x).mpr (abs_le.mpr h)
    · have hn : s.upper x<s.lower x := lt_of_not_ge (fun w => h (abs_le.mp ((s.slice_nonempty x).mp w)))
      simp [Icc_eq_empty_of_lt hn,indicator_of_notMem h]
  simp_rw [he]
  rw [integral_indicator measurableSet_Icc,integral_Icc_eq_integral_Ioc,
    intervalIntegral.integral_of_le (show -(s.m+s.wing)≤ s.m+s.wing by dsimp [b] at hb; linarith)]

theorem vertical_zero (s : Shape) (hh : s.height=Bacher.PlanarHeptagon.height 1 s.k s.w) :
    (∫ p in s.body, p.2)=0 := by
  let F := fun x : ℝ => s.upper x^2-s.lower x^2
  let b := s.m+s.wing
  have hF : Continuous F := (s.upper_cont.pow 2).sub (s.lower_cont.pow 2)
  have heven (x : ℝ) : F (-x)=F x := by simp [F,s.upper_neg,s.lower_neg]
  have H₁ : (∫ x in (0:ℝ)..s.w, F x) = -(s.w^2*(s.height-2*s.w/3)) := by
    have e : (∫ x in (0:ℝ)..s.w, F x) =
        ∫ x in (0:ℝ)..s.w, (-s.w+1*x)*((2*s.height-s.w)+(-1)*x) := by
      apply intervalIntegral.integral_congr
      intro x hx
      rw [uIcc_of_le s.hw.le] at hx
      have h : |x|=x := abs_of_nonneg hx.1
      dsimp [F]
      rw [s.upper_central (x := x) (by rw [h]; exact hx.2),
        s.lower_central (x := x) (by rw [h]; exact hx.2.trans s.hwm.le),h]
      ring
    rw [e,Bacher.PlanarWingMoments.affine_product_integral]
    ring
  have H₂ : (∫ x in s.w..s.m, F x) = 0 := by
    have e : (∫ x in s.w..s.m, F x) = ∫ _x in s.w..s.m, (0:ℝ) := by
      apply intervalIntegral.integral_congr
      intro x hx
      rw [uIcc_of_le s.hwm.le] at hx
      have h : |x|=x := abs_of_nonneg (s.hw.le.trans hx.1)
      dsimp [F]
      rw [s.upper_outer (x := x) (by rw [h]; exact hx.1),
        s.lower_central (x := x) (by rw [h]; exact hx.2),h]
      ring
    simpa using e
  have H₃ : (∫ x in s.m..b, F x) =
    ∫ u in (0:ℝ)..s.wing, ((1-u)^2-(1-s.k*u)^2) := by
    have e := intervalIntegral.integral_comp_add_left (a := 0) (b := s.wing) F s.m
    simp only [add_zero] at e
    rw [←e]
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le s.wing_pos.le] at hx
    have h : |s.m+x|=s.m+x := abs_of_nonneg (by linarith [s.hw,s.hwm,hx.1])
    dsimp [F]
    rw [s.upper_outer (by rw [h]; linarith [s.hwm,hx.1]),
      s.lower_outer (by rw [h]; linarith [hx.1]),h]
    unfold height
    ring
  have half : (∫ x in (0:ℝ)..b, F x)=0 := by
    rw [←intervalIntegral.integral_add_adjacent_intervals
      (hF.intervalIntegrable 0 s.w) (hF.intervalIntegrable s.w b),
      ←intervalIntegral.integral_add_adjacent_intervals
      (hF.intervalIntegrable s.w s.m) (hF.intervalIntegrable s.m b),
      H₁,H₂,H₃,zero_add]
    have h := Bacher.PlanarHeptagon.moment_cancellation (h := 1) (k := s.k) (w := s.w)
      (by norm_num) s.hk s.hw
    simpa [hh,wing] using h
  have evenhalf := intervalIntegral.integral_comp_neg (a := 0) (b := b) F
  simp only [heven,neg_zero,half] at evenhalf
  rw [s.vertical_moment]
  change (∫ x in (-b)..b, F x/2)=0
  rw [intervalIntegral.integral_div,←intervalIntegral.integral_add_adjacent_intervals
    (hF.intervalIntegrable (-b) 0) (hF.intervalIntegrable 0 b),←evenhalf,half]
  norm_num

theorem horizontal_zero (s : Shape) : (∫ p in s.body, p.1)=0 := by
  let e := (MeasurableEquiv.neg ℝ).prodCongr (MeasurableEquiv.refl ℝ)
  have mp : MeasurePreserving e volume volume :=
    (Measure.measurePreserving_neg (volume : Measure ℝ)).prod
      (MeasurePreserving.id (volume : Measure ℝ))
  have h := mp.setIntegral_preimage_emb e.measurableEmbedding Prod.fst s.body
  have he : e ⁻¹' s.body=s.body := by
    ext ⟨x,y⟩
    change (s.lower (-x)≤y ∧ y≤ s.upper (-x)) ↔ (s.lower x≤y ∧ y≤ s.upper x)
    rw [s.lower_neg,s.upper_neg]
  rw [he] at h
  change (∫ p in s.body, -p.1)=∫ p in s.body, p.1 at h
  rw [integral_neg] at h
  linarith

theorem moment_zero (s : Shape) (hh : s.height=Bacher.PlanarHeptagon.height 1 s.k s.w) :
    (∫ p in s.body, p)=0 := by
  have hi : IntegrableOn (fun p : Plane => p) s.body :=
    continuous_id.continuousOn.integrableOn_compact s.compact_body
  have A := (ContinuousLinearMap.fst ℝ ℝ ℝ).integral_comp_comm hi
  have B := (ContinuousLinearMap.snd ℝ ℝ ℝ).integral_comp_comm hi
  apply Prod.ext
  · exact A.symm.trans s.horizontal_zero
  · exact B.symm.trans (s.vertical_zero hh)

end
end Bacher.HeptagonBody.Shape

namespace Bacher.HeptagonBody.Shape

open Set

noncomputable section

inductive OutsideEdge | center | top | steep deriving DecidableEq

instance : Fintype OutsideEdge :=
  ⟨{.center,.top,.steep},by intro i; cases i <;> simp⟩

def signed (sign : Bool) (t : ℝ) : ℝ := if sign then t else -t

@[simp] theorem signed_abs (sign : Bool) (t : ℝ) : |signed sign t|=|t| := by
  cases sign <;> simp [signed]

def slope (s : Shape) : OutsideEdge → ℝ
  | .center => 1
  | .top => -1
  | .steep => s.k

def intercept (s : Shape) : OutsideEdge → ℝ
  | .center => -s.height
  | .top => s.height
  | .steep => -s.k*s.m-1

def leftEnd (s : Shape) : OutsideEdge → ℝ
  | .center => 0
  | .top => s.m
  | .steep => s.m+s.mid

def rightEnd (s : Shape) : OutsideEdge → ℝ
  | .center => s.w
  | .top => s.m+s.wing
  | .steep => s.m+s.wing

def ray (sign : Bool) (a b x : ℝ) : Plane := (signed sign x,a*x+b)

def outsideArc (s : Shape) (i : Bool × OutsideEdge) : Set Plane :=
  ray i.1 (s.slope i.2) (s.intercept i.2) '' Ioo (s.leftEnd i.2) (s.rightEnd i.2)

theorem leftEnd_nonneg (s : Shape) (i : OutsideEdge) : 0≤ s.leftEnd i := by
  cases i <;> dsimp [leftEnd] <;> linarith [s.hw,s.hwm,s.mid_pos]

theorem end_lt (s : Shape) (i : OutsideEdge) : s.leftEnd i< s.rightEnd i := by
  cases i <;> dsimp [leftEnd,rightEnd] <;> linarith [s.hw,s.wing_pos,s.mid_lt_wing]

theorem arc_subset (s : Shape) (i : Bool × OutsideEdge) : s.outsideArc i ⊆ s.exterior := by
  rintro _ ⟨t,⟨hl,hr⟩,rfl⟩
  have ht : 0<t := lt_of_le_of_lt (s.leftEnd_nonneg i.2) hl
  rw [ray,s.exterior_iff,signed_abs,abs_of_pos ht]
  obtain ⟨sign,i⟩ := i
  cases i <;> simp only [slope,intercept,leftEnd,rightEnd] at *
  · exact Or.inl ⟨hr,by ring⟩
  · exact Or.inr (Or.inl ⟨hl,hr.le,by ring⟩)
  · exact Or.inr (Or.inr ⟨hl,hr.le,by ring⟩)

theorem arc_disjoint (s : Shape) : Pairwise (fun i j => Disjoint (s.outsideArc i) (s.outsideArc j)) := by
  rintro ⟨i,A⟩ ⟨j,B⟩ hne
  rw [Set.disjoint_left]
  rintro _ ⟨x,⟨hx,hx'⟩,rfl⟩ ⟨y,⟨hy,hy'⟩,he⟩
  have px : 0<x := lt_of_le_of_lt (s.leftEnd_nonneg A) hx
  have py : 0<y := lt_of_le_of_lt (s.leftEnd_nonneg B) hy
  have ex : signed j y=signed i x := congrArg Prod.fst he
  have ey : s.slope B*y+s.intercept B=s.slope A*x+s.intercept A := congrArg Prod.snd he
  have same : j=i := by
    cases i <;> cases j <;> simp_all [signed] <;> linarith
  subst j
  have xy : y=x := by cases i <;> simpa [signed] using ex
  subst y
  change s.leftEnd A<x at hx
  change x< s.rightEnd A at hx'
  change s.leftEnd B<x at hy
  change x< s.rightEnd B at hy'
  have kpos : 0< s.k+1 := by linarith [s.hk]
  have impossible (h : x< s.m+s.wing) :
      s.k*x+(-s.k*s.m-1) ≠ -1*x+s.height := by
    intro heq
    unfold height at heq
    nlinarith only [mul_pos kpos (sub_pos.mpr h),s.wing_identity,heq]
  cases A <;> cases B <;> simp only [leftEnd,rightEnd,slope,intercept] at *
  all_goals first | exact hne rfl | exact impossible hx' ey | exact impossible hy' ey.symm |
    linarith [s.hwm,s.mid_pos]

def innerCap (s : Shape) : Set Plane :=
    (fun t : ℝ => (t,s.height-s.w)) '' Ioo (-s.w) s.w

def innerSide (s : Shape) (b : Bool) : Set Plane :=
    ray b s.k (-s.k*s.m-1) '' Ioo s.m (s.m+s.mid)

theorem inner_union (s : Shape) : s.inner=s.innerCap ∪ s.innerSide false ∪ s.innerSide true := by
  ext ⟨x,y⟩
  rw [s.inner_iff]
  have hm : 0< s.m := lt_trans s.hw s.hwm
  constructor
  · rintro (⟨hx,rfl⟩|⟨hx,hb,hy⟩)
    · exact Or.inl (Or.inl ⟨x,abs_lt.mp hx,rfl⟩)
    · rcases le_or_gt 0 x with h|h
      · rw [abs_of_nonneg h] at hx hb hy
        exact Or.inr ⟨x,⟨hx,hb⟩,by dsimp [ray,signed]; congr 1; nlinarith⟩
      · rw [abs_of_neg h] at hx hb hy
        exact Or.inl (Or.inr ⟨-x,⟨hx,hb⟩,by simp [ray,signed]; nlinarith⟩)
  · rintro ((⟨t,h,e⟩|⟨t,⟨hl,hr⟩,e⟩)|⟨t,⟨hl,hr⟩,e⟩)
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
      exact Or.inl ⟨abs_lt.mpr h,rfl⟩
    all_goals
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
      simp only [signed_abs,abs_of_pos (lt_trans hm hl)]
      exact Or.inr ⟨hl,hr,by ring⟩

theorem exterior_covered (s : Shape) : s.exterior ⊆
    ⋃ i : Bool × OutsideEdge, ray i.1 (s.slope i.2) (s.intercept i.2) ''
      Icc (s.leftEnd i.2) (s.rightEnd i.2) := by
  rintro ⟨x,y⟩ h
  let sign := decide (0≤x)
  have hs : signed sign |x|=x := by
    by_cases hx : 0≤x
    · simp [signed,sign,hx,abs_of_nonneg hx]
    · simp [signed,sign,hx,abs_of_neg (lt_of_not_ge hx)]
  rcases (s.exterior_iff x y).mp h with ⟨hx,hy⟩|⟨hx,hb,hy⟩|⟨hx,hb,hy⟩
  · exact mem_iUnion.mpr ⟨(sign,.center),|x|,⟨abs_nonneg _,hx.le⟩,
      by ext <;> simp [ray,hs,slope,intercept,hy]; ring⟩
  · exact mem_iUnion.mpr ⟨(sign,.top),|x|,⟨hx.le,hb⟩,
      by ext <;> simp [ray,hs,slope,intercept,hy]; ring⟩
  · exact mem_iUnion.mpr ⟨(sign,.steep),|x|,⟨hx.le,hb⟩,
      by ext <;> simp [ray,hs,slope,intercept,hy]; ring⟩

end
end Bacher.HeptagonBody.Shape

namespace Bacher.HeptagonChart

open Set MeasureTheory
open scoped ENNReal

noncomputable section

abbrev Plane := ℝ × ℝ
abbrev E := EuclideanSpace ℝ (Fin 2)

def point (x y : ℝ) : E := WithLp.toLp 2 ![x,y]

@[simp] theorem coordinate_zero (x y : ℝ) : point x y 0=x := rfl
@[simp] theorem coordinate_one (x y : ℝ) : point x y 1=y := rfl

def chart (a : ℝ) (ha : a ≠ 0) : Plane ≃L[ℝ] E :=
  LinearEquiv.toContinuousLinearEquiv {
    toFun := fun p => point (a*p.1) p.2
    invFun := fun p => (p 0/a,p 1)
    left_inv := by rintro ⟨x,y⟩; simp [ha]
    right_inv := by
      intro p
      ext i
      fin_cases i <;> simp
      field_simp
    map_add' := by
      rintro ⟨x,y⟩ ⟨z,w⟩
      ext i
      fin_cases i <;> simp [point,mul_add]
    map_smul' := by
      rintro c ⟨x,y⟩
      ext i
      fin_cases i <;> simp [point,mul_left_comm] }

def line (a s t x : ℝ) : E := point (a*x) (s*x+t)

theorem line_eq (a s t : ℝ) :
    line a s t = (AffineMap.lineMap (point 0 t) (point a (s+t)) : ℝ → E) := by
  funext x
  rw [AffineMap.lineMap_apply_module]
  ext i
  fin_cases i <;> simp [line,point] <;> ring

theorem line_dist (a s t : ℝ) : dist (point 0 t) (point a (s+t))=Real.sqrt (a^2+s^2) := by
  simp [EuclideanSpace.dist_eq,Fin.sum_univ_two,point,Real.dist_eq]

theorem line_measure (a s t : ℝ) (S : Set ℝ) :
    μH[1] (line a s t '' S) = ENNReal.ofReal (Real.sqrt (a^2+s^2))*volume S := by
  rw [line_eq,hausdorffMeasure_lineMap_image,hausdorffMeasure_real]
  change ((nndist (point 0 t) (point a (s+t)) : ℝ≥0∞)*volume S) = _
  rw [← ENNReal.ofReal_coe_nnreal]
  simp [line_dist]

theorem measurable_line_image {a s t : ℝ} (ha : a≠0) {S : Set ℝ} (hS : MeasurableSet S) :
    MeasurableSet (line a s t '' S) := by
  have e : line a s t '' S = (fun p : E => p 0/a) ⁻¹' S ∩ {p : E | p 1=s*(p 0/a)+t} := by
    ext p
    constructor
    · rintro ⟨x,hx,rfl⟩
      simpa [line,ha] using hx
    · rintro ⟨hx,hy⟩
      refine ⟨p 0/a,hx,?_⟩
      ext i
      fin_cases i <;> simp [line] <;> first | exact hy.symm | field_simp
  rw [e]
  exact (hS.preimage (by fun_prop)).inter (isClosed_eq (by fun_prop) (by fun_prop)).measurableSet

end
end Bacher.HeptagonChart

namespace Bacher.HeptagonBody.Shape

open Set MeasureTheory Bacher.HeptagonChart
open scoped ENNReal

noncomputable section

theorem chart_ray_image {a : ℝ} (ha : a≠0) (b : Bool) (k h : ℝ) (S : Set ℝ) :
    chart a ha '' (ray b k h '' S) = line (signed b a) k h '' S := by
  rw [image_image]
  congr 1
  funext x
  change point (a*signed b x) (k*x+h)=point (signed b a*x) (k*x+h)
  cases b <;> simp [signed]

theorem ray_length {a : ℝ} (ha : a≠0) (b : Bool) (k h : ℝ) (S : Set ℝ) :
    μH[1] (chart a ha '' (ray b k h '' S)) =
    ENNReal.ofReal (Real.sqrt (a^2+k^2))*volume S := by
  rw [chart_ray_image ha,line_measure]
  cases b <;> simp [signed]

theorem measurable_ray {a : ℝ} (ha : a≠0) (b : Bool) (k h : ℝ) {S : Set ℝ}
    (hS : MeasurableSet S) : MeasurableSet (chart a ha '' (ray b k h '' S)) := by
  rw [chart_ray_image ha]
  exact measurable_line_image (by cases b <;> simp [signed,ha]) hS

def edgeLength (s : Shape) (a : ℝ) (i : OutsideEdge) : ℝ :=
  (s.rightEnd i-s.leftEnd i)*Real.sqrt (a^2+s.slope i^2)

theorem outside_arc_length (s : Shape) {a : ℝ} (ha : a≠0) (i : Bool × OutsideEdge) :
    μH[1] (chart a ha '' s.outsideArc i) = ENNReal.ofReal (s.edgeLength a i.2) := by
  rw [outsideArc,ray_length,Real.volume_Ioo,← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
  simp only [edgeLength,mul_comm]

theorem outer_lower (s : Shape) {a : ℝ} (ha : a≠0) :
    ENNReal.ofReal (2*((s.w+s.wing)*Real.sqrt (a^2+1)
      +(s.wing-s.mid)*Real.sqrt (a^2+s.k^2))) ≤ μH[1] (chart a ha '' s.exterior) := by
  let E := fun i : Bool × OutsideEdge => chart a ha '' s.outsideArc i
  have small : (⋃ i, E i) ⊆ chart a ha '' s.exterior :=
    iUnion_subset (fun i => image_mono (s.arc_subset i))
  have dis : Pairwise (fun i j => Disjoint (E i) (E j)) := by
    intro i j h
    exact Set.disjoint_image_of_injective (chart a ha).injective (s.arc_disjoint h)
  have mb (i : Bool × OutsideEdge) : MeasurableSet (E i) :=
    measurable_ray ha i.1 _ _ measurableSet_Ioo
  have hl := measure_mono (μ := μH[1]) small
  rw [measure_iUnion dis mb,tsum_fintype] at hl
  simp only [E,s.outside_arc_length ha] at hl
  have np (i : Bool × OutsideEdge) : 0≤ s.edgeLength a i.2 :=
    mul_nonneg (sub_nonneg.mpr (s.end_lt i.2).le) (Real.sqrt_nonneg _)
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => np i)] at hl
  have univE : (Finset.univ : Finset OutsideEdge)={.center,.top,.steep} := rfl
  convert hl using 2
  rw [Fintype.sum_prod_type,Fintype.sum_bool]
  simp [univE,edgeLength,rightEnd,leftEnd,slope]
  ring

theorem outer_finite (s : Shape) {a : ℝ} (ha : a≠0) :
    μH[1] (chart a ha '' s.exterior)≠⊤ := by
  have hs := image_mono (f := chart a ha) s.exterior_covered
  rw [Set.image_iUnion] at hs
  apply ne_top_of_le_ne_top _ ((measure_mono (μ := μH[1]) hs).trans (measure_iUnion_le _))
  rw [tsum_fintype]
  simp only [ray_length,Real.volume_Icc]
  exact ENNReal.sum_ne_top.mpr (fun _ _ => ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)

theorem inner_upper (s : Shape) {a : ℝ} (ha : 0<a) :
    μH[1] (chart a ha.ne' '' s.inner) ≤
    ENNReal.ofReal (2*(s.w*a+s.mid*Real.sqrt (a^2+s.k^2))) := by
  rw [s.inner_union,image_union,image_union]
  have A : μH[1] (chart a ha.ne' '' s.innerCap) =
      ENNReal.ofReal (2*s.w*a) := by
    have e : s.innerCap=ray true 0 (s.height-s.w) '' Ioo (-s.w) s.w := by
      change (fun x => (x,s.height-s.w)) '' _ =
        (fun x => (signed true x,0*x+(s.height-s.w))) '' _
      simp [signed]
    rw [e,ray_length,Real.volume_Ioo,← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
    rw [show a^2+(0:ℝ)^2=a^2 by ring,Real.sqrt_sq ha.le]
    congr 1
    ring
  have B (b : Bool) : μH[1] (chart a ha.ne' '' s.innerSide b) =
      ENNReal.ofReal (s.mid*Real.sqrt (a^2+s.k^2)) := by
    rw [innerSide,ray_length,Real.volume_Ioo,← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
    simp [mul_comm]
  have hX := measure_union_le (μ := μH[1]) (chart a ha.ne' '' s.innerCap)
    (chart a ha.ne' '' s.innerSide false)
  have hY := measure_union_le (μ := μH[1])
    (chart a ha.ne' '' s.innerCap ∪ chart a ha.ne' '' s.innerSide false)
    (chart a ha.ne' '' s.innerSide true)
  apply (hY.trans (add_le_add_left hX _)).trans_eq
  have hw := s.hw
  have hm := s.mid_pos
  rw [A,B,B,←ENNReal.ofReal_add (by positivity) (by positivity),
    ←ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  ring

theorem inner_positive (s : Shape) {a : ℝ} (ha : 0<a) :
    0<μH[1] (chart a ha.ne' '' s.inner) := by
  have sub : ray true 0 (s.height-s.w) '' Ioo (-s.w) s.w ⊆ s.inner := by
    rw [s.inner_union]
    intro p h
    apply Or.inl (Or.inl _)
    simpa [innerCap,ray,signed] using h
  have hh := measure_mono (μ := μH[1]) (image_mono (f := chart a ha.ne') sub)
  rw [ray_length,Real.volume_Ioo] at hh
  apply lt_of_lt_of_le _ hh
  exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (Real.sqrt_pos.mpr (by positivity))).ne'
    (ENNReal.ofReal_pos.mpr (by linarith [s.hw])).ne'

end
end Bacher.HeptagonBody.Shape

namespace Bacher.HeptagonSharpness

open Set MeasureTheory HeptagonBody HeptagonChart
open scoped ENNReal

noncomputable section

private theorem height_admissible {n : ℝ} (hn : 3≤n) :
    1/n^2 < PlanarHeptagon.height 1 n (1/n^2)-1 := by
  let z := n-3
  have hz : 0≤z := sub_nonneg.mpr hn
  have hn' : n=z+3 := by unfold z; ring
  rw [hn']
  unfold PlanarHeptagon.height
  field_simp
  ring_nf
  linarith only [hz,pow_nonneg hz 2,pow_nonneg hz 3,pow_nonneg hz 4,
    pow_nonneg hz 5,pow_nonneg hz 6,pow_nonneg hz 7]

def family (n : ℝ) (hn : 3≤n) : Shape where
  k := n
  m := PlanarHeptagon.height 1 n (1/n^2)-1
  w := 1/n^2
  hk := by linarith
  hw := by positivity
  hwm := height_admissible hn

private theorem centered (s : Shape) {a : ℝ} (ha : a ≠ 0)
    (hh : s.height=PlanarHeptagon.height 1 s.k s.w) :
    (∫ p in chart a ha '' s.body, p) = 0 := by
  let e := chart a ha
  let : (volume : Measure HeptagonBody.Plane).IsAddHaarMeasure := by
    change ((volume : Measure ℝ).prod (volume : Measure ℝ)).IsAddHaarMeasure
    infer_instance
  obtain ⟨c,_,hc⟩ := e.symm.toLinearEquiv.toLinearMap.exists_map_addHaar_eq_smul_addHaar
    volume volume e.symm.surjective
  have mapEq : Measure.map e.symm volume=c • volume := hc
  have ch := e.symm.toHomeomorph.isClosedEmbedding.setIntegral_map (μ := volume)
    (f := fun q : HeptagonBody.Plane => e q) s.body
  change (∫ q in s.body, e q ∂Measure.map e.symm volume) =
    ∫ p in e.symm ⁻¹' s.body, e (e.symm p) at ch
  rw [mapEq] at ch
  simp only [e.apply_symm_apply,Measure.restrict_smul,integral_smul_measure] at ch
  have hi : IntegrableOn (fun p : HeptagonBody.Plane => p) s.body :=
    continuous_id.continuousOn.integrableOn_compact s.compact_body
  have hzero := e.toContinuousLinearMap.integral_comp_comm hi
  change (∫ p in s.body, e p) = e (∫ p in s.body, p) at hzero
  rw [s.moment_zero hh,map_zero] at hzero
  rw [hzero,smul_zero] at ch
  change (∫ p in e '' s.body, p)=0
  simpa only [e.image_eq_preimage_symm] using ch.symm

private theorem map_frontier (e : HeptagonBody.Plane ≃L[ℝ] E) (C : Set HeptagonBody.Plane) :
    e '' frontier C=frontier (e '' C) := e.toHomeomorph.image_frontier C

private theorem map_interior (e : HeptagonBody.Plane ≃L[ℝ] E) (C : Set HeptagonBody.Plane) :
    e '' interior C=interior (e '' C) := e.toHomeomorph.image_interior C

private theorem outer_transport (s : Shape) {a : ℝ} (ha : a≠0) :
    {p ∈ frontier (chart a ha '' s.body) | -p∉chart a ha '' s.body} =
    chart a ha '' s.exterior := by
  let e := chart a ha
  ext y
  obtain ⟨x,rfl⟩ := e.surjective y
  change (e x ∈ frontier (e '' s.body) ∧ -e x∉e '' s.body) ↔ e x∈e '' s.exterior
  rw [←map_frontier,←e.map_neg]
  simp only [e.injective.mem_set_image]
  rfl

private theorem inner_transport (s : Shape) {a : ℝ} (ha : a≠0) :
    {p ∈ frontier (chart a ha '' s.body) | -p∈interior (chart a ha '' s.body)} =
    chart a ha '' s.inner := by
  let e := chart a ha
  ext y
  obtain ⟨x,rfl⟩ := e.surjective y
  change (e x ∈ frontier (e '' s.body) ∧ -e x∈interior (e '' s.body)) ↔ e x∈e '' s.inner
  rw [←map_frontier,←map_interior,←e.map_neg]
  simp only [e.injective.mem_set_image]
  rfl

theorem sharpness (r : ℝ) (hr : r<3) : ∃ C : Set E,
    IsCompact C ∧ Convex ℝ C ∧ (0:E)∈interior C ∧ (∫ x in C, x)=0 ∧
    0<(μH[1] {p ∈ frontier C | -p∈interior C}).toReal ∧
    r < (μH[1] {p ∈ frontier C | -p∉C}).toReal /
      (μH[1] {p ∈ frontier C | -p∈interior C}).toReal := by
  let R := max r 0
  have hR : R<3 := max_lt hr (by norm_num)
  have hR0 : 0≤R := le_max_right .. 
  obtain ⟨N,hN⟩ := exists_nat_gt (max 3 (9/(3-R)))
  let n : ℝ := N
  have hn : 3≤n := (lt_of_le_of_lt (le_max_left ..) hN).le
  have hn0 : 0<n := by linarith
  have rn : 9/(3-R)<n := lt_of_le_of_lt (le_max_right ..) hN
  have hratio : R<PlanarHeptagon.lengthRatio n := by
    have hh := (div_lt_iff₀ (sub_pos.mpr hR)).mp rn
    have hdiv : 9/n<3-R := (div_lt_iff₀ hn0).mpr (by nlinarith)
    exact lt_trans (by linarith) (PlanarHeptagon.ratio_lower_estimate (by linarith))
  let s := family n hn
  have ha : 0<n^2 := by positivity
  let e := chart (n^2) ha.ne'
  refine ⟨e '' s.body,s.compact_body.image e.continuous,s.convex_body.linear_image
      e.toLinearEquiv.toLinearMap,?_,centered s ha.ne' ?_,?_,?_⟩
  · rw [←map_interior]
    exact ⟨0,s.zero_interior,map_zero e⟩
  · dsimp [s,family,Shape.height]
    ring
  · rw [inner_transport]
    exact ENNReal.toReal_pos (s.inner_positive ha).ne'
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (s.inner_upper ha))
  · rw [inner_transport,outer_transport]
    have fe := s.outer_finite ha.ne'
    have fi := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (s.inner_upper ha)
    have pos := ENNReal.toReal_pos (s.inner_positive ha).ne' fi
    have hL := ENNReal.toReal_mono fe (s.outer_lower ha.ne')
    have hU := ENNReal.toReal_mono ENNReal.ofReal_ne_top (s.inner_upper ha)
    let A := Real.sqrt (n^4+1)
    let B := Real.sqrt (n^4+n^2)
    have hp : 0≤(s.w+s.wing)*Real.sqrt ((n^2)^2+1)+
      (s.wing-s.mid)*Real.sqrt ((n^2)^2+s.k^2) := by
      have := s.hw
      have := s.wing_pos
      have := s.mid_lt_wing
      positivity
    rw [ENNReal.toReal_ofReal (mul_nonneg (by norm_num) hp)] at hL
    rw [ENNReal.toReal_ofReal (by have := s.hw; have := s.mid_pos; positivity)] at hU
    have n4 : (n^2)^2 = n^4 := by ring
    change R<((1/n^2+2/(n+1))*A+(2/(n+1)-1/n)*B)/(1+B/n) at hratio
    have de : 0<1+B/n := by dsimp [B]; positivity
    have hgap := (lt_div_iff₀ de).mp hratio
    change _ ≤ 2*(1/n^2*n^2+1/n*Real.sqrt ((n^2)^2+n^2)) at hU
    change 2*((1/n^2+2/(n+1))*Real.sqrt ((n^2)^2+1)+
      (2/(n+1)-1/n)*Real.sqrt ((n^2)^2+n^2)) ≤ _ at hL
    rw [n4] at hL hU
    rw [one_div_mul_cancel (ne_of_gt ha)] at hU
    change _ ≤ 2*(1+1/n*B) at hU
    change 2*((1/n^2+2/(n+1))*A+(2/(n+1)-1/n)*B) ≤ _ at hL
    apply (le_max_left r 0).trans_lt ((lt_div_iff₀ pos).mpr ?_)
    calc
      _ ≤ R * (2*(1+1/n*B)) := mul_le_mul_of_nonneg_left hU hR0
      _ < 2*((1/n^2+2/(n+1))*A+(2/(n+1)-1/n)*B) := by
        rw [show 1/n*B=B/n by ring]
        linarith
      _ ≤ _ := hL

end
end Bacher.HeptagonSharpness


theorem OMA.solution : type_of% @OMA.S_mo_60191.main :=
  ⟨TriangleSurface.Wide.unbounded_euclidean, Bacher.HeptagonSharpness.sharpness⟩
