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

theorem OMA.solution : type_of% @OMA.S_mo_60191.main :=
  TriangleSurface.Wide.unbounded_euclidean
