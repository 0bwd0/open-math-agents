import OMAReductions.R_mo_494950_R1_H2_R1

/-! Realize every qualifying finite cube-grid walk by a continuous rectangular
fold. Local turns use two isometric triangles. Successive endpoints agree
along each whole seam. The four corners of a flat visit certify coverage of
the whole face square. Finally rescale and cut the strip into equal sheets. -/
namespace CubeStrip

open MeasureTheory Set
open scoped ENNReal MeasureTheory
noncomputable section
open OMA.S_mo_494950

private def box (l w : ℝ) : Set Plane :=
  WithLp.ofLp ⁻¹' (Set.Icc (0 : Fin 2 → ℝ) ![l,w])

private theorem box_mem {l w : ℝ} {x : Plane} :
    x ∈ box l w ↔ (0 ≤ x 0 ∧ x 0 ≤ l) ∧ (0 ≤ x 1 ∧ x 1 ≤ w) := by
  change ((∀ i, 0 ≤ x i) ∧ ∀ i, x i ≤ ![l,w] i) ↔ _
  simp [Fin.forall_fin_two,and_assoc,and_left_comm]

private theorem box_closed (l w : ℝ) : IsClosed (box l w) :=
  isClosed_Icc.preimage (PiLp.continuous_ofLp 2 _)

private theorem box_compact (l w : ℝ) : IsCompact (box l w) := by
  exact (PiLp.homeomorph 2 _).isCompact_preimage.mpr isCompact_Icc

private theorem box_convex (l w : ℝ) : Convex ℝ (box l w) := by
  exact (convex_Icc _ _).linear_preimage (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).toLinearMap

private theorem box_interior {l w : ℝ} (hl : 0 < l) (hw : 0 < w) :
    (interior (box l w)).Nonempty := by
  let U : Set Plane := WithLp.ofLp ⁻¹' Set.univ.pi (fun i : Fin 2 => Set.Ioo (0:ℝ) (![l,w] i))
  have hu : IsOpen U := (isOpen_set_pi Set.finite_univ (fun _ _ => isOpen_Ioo)).preimage
    (PiLp.continuous_ofLp 2 _)
  have sub : U ⊆ box l w := by
    intro x hx
    have h : ∀ i, 0 < x i ∧ x i < ![l,w] i := by simpa [U,Set.mem_pi] using hx
    exact box_mem.mpr ⟨⟨(h 0).1.le,(h 0).2.le⟩,⟨(h 1).1.le,(h 1).2.le⟩⟩
  apply (show U.Nonempty from ?_).mono ((interior_maximal sub hu))
  refine ⟨WithLp.toLp 2 ![l/2,w/2],?_⟩
  simp [U,Set.mem_pi,Fin.forall_fin_two,hl,hw]

private theorem box_area {l w : ℝ} (hl : 0 ≤ l) (hw : 0 ≤ w) :
    (volume (box l w)).toReal=l*w := by
  unfold box
  rw [(PiLp.volume_preserving_ofLp (Fin 2)).measure_preimage measurableSet_Icc.nullMeasurableSet]
  simp [Real.volume_Icc_pi,Fin.prod_univ_two,hl,hw,ENNReal.toReal_mul]

private def shift (t : ℝ) : Plane := WithLp.toLp 2 ![t,0]

private theorem cut_fold {S R : Set Plane} {g : Plane → Space} (hg : Fold S g)
    (hR : IsClosed R) (hc : Convex ℝ R) (v : Plane) (sub : ∀ x ∈ R, x+v ∈ S) :
    Fold R (fun x => g (x+v)) := by
  classical
  obtain ⟨hg,P,hP,hgP⟩ := hg
  refine ⟨hg.comp (continuous_id.add continuous_const).continuousOn sub,?_⟩
  let part (C : Set Plane) := R ∩ (fun x : Plane => x+v) ⁻¹' C
  refine ⟨P.image part,?_,?_⟩
  · ext x
    simp only [Set.mem_iUnion,Finset.mem_image]
    constructor
    · intro hx
      have hs := sub x hx
      rw [hP] at hs
      obtain ⟨C,hC⟩ := Set.mem_iUnion.mp hs
      obtain ⟨hm,hxC⟩ := Set.mem_iUnion.mp hC
      exact ⟨part C,⟨⟨C,hm,rfl⟩,hx,hxC⟩⟩
    · rintro ⟨_,⟨⟨C,_,rfl⟩,hx,_⟩⟩
      exact hx
  · intro C hC
    obtain ⟨D,hD,rfl⟩ := Finset.mem_image.mp hC
    obtain ⟨hd,hcD,hgD⟩ := hgP D hD
    refine ⟨hR.inter (hd.preimage (continuous_id.add continuous_const)),?_,?_⟩
    · apply hc.inter
      intro x hx y hy a b ha hb hab
      change (a • x + b • y)+v ∈ D
      have he : a • (x+v)+b • (y+v)=(a • x+b • y)+v := by
        rw [smul_add,smul_add,add_add_add_comm,← add_smul,hab,one_smul]
      rw [← he]
      exact hcD hx hy ha hb hab
    · intro x hx y hy
      exact (hgD _ hx.2 _ hy.2).trans (dist_add_right ..)

private theorem cut_mem {n : ℕ} (hn : 0 < n) {l w : ℝ} (hl : 0 < l) (hw : 0 < w)
    (x : Plane) (hx : x ∈ box (n*l) w) :
    ∃ j : Fin n, x-shift (j.val*l) ∈ box l w := by
  have split_intervals (m : ℕ) (hm : 0 < m) (t : ℝ) (ht : 0 ≤ t) (hb : t ≤ m*l) :
      ∃ j : Fin m, j.val*l ≤ t ∧ t ≤ j.val*l+l := by
    induction m with
    | zero => omega
    | succ m ih =>
      by_cases h : m*l ≤ t
      · exact ⟨⟨m,Nat.lt_succ_self _⟩,h,by push_cast at hb; linarith⟩
      · have hm' : 0 < m := by
          by_contra! hz
          have he : m=0 := by omega
          subst m
          exact h (by simpa using ht)
        obtain ⟨j,hj⟩ := ih hm' (le_of_not_ge h)
        exact ⟨j.castSucc,hj⟩
  obtain ⟨⟨h0,h1⟩,h2⟩ := box_mem.mp hx
  obtain ⟨j,lo,hi⟩ := split_intervals n hn (x 0) h0 h1
  refine ⟨j,box_mem.mpr ?_⟩
  change (0 ≤ x 0-j.val*l ∧ x 0-j.val*l ≤ l) ∧ (0 ≤ x 1-0 ∧ x 1-0 ≤ w)
  exact ⟨⟨by linarith,by linarith⟩,by simpa using h2⟩

theorem congruent_pieces {n : ℕ} (hn : 0 < n) {l w : ℝ} (hl : 0 < l) (hw : 0 < w)
    {g : Plane → Space} (hg : Fold (box (n*l) w) g)
    (covers : surface ⊆ g '' box (n*l) w) : l*w ∈ feasible n := by
  refine ⟨box l w,box_compact ..,box_convex ..,box_interior hl hw,box_area hl.le hw.le,
    fun j x => g (x+shift (j.val*l)),?_,?_⟩
  · intro j
    apply cut_fold hg (box_closed ..) (box_convex ..)
    intro x hx
    obtain ⟨⟨h0,h1⟩,h2⟩ := box_mem.mp hx
    apply box_mem.mpr
    change (0 ≤ x 0+j.val*l ∧ x 0+j.val*l ≤ n*l) ∧ (0 ≤ x 1+0 ∧ x 1+0 ≤ w)
    have hj : (j.val:ℝ)+1 ≤ n := by exact_mod_cast j.isLt
    exact ⟨⟨by positivity,by nlinarith [mul_le_mul_of_nonneg_right hj hl.le]⟩,by simpa using h2⟩
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := covers hy
    obtain ⟨j,hj⟩ := cut_mem hn hl hw x hx
    exact ⟨j,x-shift (j.val*l),hj,by simp⟩

end

open OMA.S_mo_494950
open Set MeasureTheory
noncomputable section
private def triple (a b c : ℝ) : Space := WithLp.toLp 2 ![a,b,c]
private def point (a b : ℝ) : Plane := WithLp.toLp 2 ![a,b]

private theorem dist3 (a b c x y z : ℝ) :
    dist (triple a b c) (triple x y z)=Real.sqrt ((a-x)^2+(b-y)^2+(c-z)^2) := by
  rw [EuclideanSpace.dist_eq]
  congr 1
  simp [triple,Fin.sum_univ_three,Real.dist_eq,sq_abs,add_assoc]
private theorem dist2 (x y : Plane) :
    dist x y=Real.sqrt ((x 0-y 0)^2+(x 1-y 1)^2) := by
  rw [EuclideanSpace.dist_eq]
  simp [Fin.sum_univ_two,Real.dist_eq,sq_abs]


private theorem post_fold {g : Plane → Space} {S : Set Plane} (hg : Fold S g)
    {f : Space → Space} (hf : Isometry f) : Fold S (f ∘ g) := by
  obtain ⟨hc,P,hP,hi⟩ := hg
  refine ⟨hf.continuous.comp_continuousOn hc,P,hP,?_⟩
  intro C hC
  obtain ⟨h1,h2,h3⟩ := hi C hC
  exact ⟨h1,h2, fun x hx y hy => (hf.dist_eq _ _).trans (h3 x hx y hy)⟩

end

open OMA.S_mo_494950 Set MeasureTheory
noncomputable section

/-- Folded faces can be joined whenever their maps agree on all common seams. -/
theorem paste_folds {ι : Type*} [Fintype ι] (D : ι → Set Plane) (g : ι → Plane → Space)
    (closed : ∀ i, IsClosed (D i)) (folds : ∀ i,Fold (D i) (g i))
    (seams : ∀ i j x, x ∈ D i → x ∈ D j → g i x=g j x) :
    ∃ G, Fold (⋃ i,D i) G ∧ ∀ i, EqOn G (g i) (D i) := by
  classical
  let G (x : Plane) := if hx : ∃ i,x ∈ D i then g hx.choose x else 0
  have agrees (i : ι) : EqOn G (g i) (D i) := by
    intro x hx
    have he : ∃ j,x ∈ D j := ⟨i,hx⟩
    simpa only [G,dif_pos he] using seams he.choose i x he.choose_spec hx
  refine ⟨G,⟨?_,?_⟩,agrees⟩
  · apply (locallyFinite_of_finite D).continuousOn_iUnion closed
    intro i
    exact (folds i).1.congr (agrees i)
  · choose P cover good using fun i => (folds i).2
    let allP := Finset.univ.biUnion P
    refine ⟨allP,?_,?_⟩
    · ext x
      simp only [Set.mem_iUnion]
      constructor
      · rintro ⟨i,hi⟩
        rw [cover i] at hi
        obtain ⟨C,hC⟩ := Set.mem_iUnion.mp hi
        obtain ⟨hm,mx⟩ := Set.mem_iUnion.mp hC
        exact ⟨C,Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hm⟩,mx⟩
      · rintro ⟨C,hm,mx⟩
        obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp hm
        exact ⟨i,by rw [cover i];exact Set.mem_iUnion.mpr ⟨C,Set.mem_iUnion.mpr ⟨hi,mx⟩⟩⟩
    · intro C hC
      obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp hC
      obtain ⟨cl,cv,iso⟩ := good i C hi
      have sub : C ⊆ D i := by
        rw [cover i]
        intro x hx
        exact Set.mem_iUnion.mpr ⟨C,Set.mem_iUnion.mpr ⟨hi,hx⟩⟩
      refine ⟨cl,cv,?_⟩
      intro x hx y hy
      rw [agrees i (sub hx),agrees i (sub hy)]
      exact iso x hx y hy

private def diag (p : Plane) : Space := triple (min (p 0) (p 1)) (max (p 0) (p 1)) 0

/-- A diagonal fold sends opposite ordered seams to adjacent sides of a unit square. -/
theorem diagonal_fold : Fold univ diag := by
  classical
  let C (s : Bool) : Set Plane := if s then {p | p 0 ≤ p 1} else {p | p 1 ≤ p 0}
  have c0 : Continuous (fun p : Plane => p 0) := by fun_prop
  have c1 : Continuous (fun p : Plane => p 1) := by fun_prop
  have cg : Continuous diag := by
    unfold diag triple
    apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
    apply continuous_pi
    intro i
    fin_cases i <;> simp <;> fun_prop
  refine ⟨cg.continuousOn,Finset.univ.image C,?_,?_⟩
  · ext x
    simp [C,le_total]
  · intro D hD
    obtain ⟨s,_,rfl⟩ := Finset.mem_image.mp hD
    cases s
    · refine ⟨isClosed_le c1 c0,?_,?_⟩
      · intro x hx y hy a b ha hb hab
        exact add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)
      · intro x hx y hy
        change x 1 ≤ x 0 at hx
        change y 1 ≤ y 0 at hy
        simp [diag,min_eq_right hx,max_eq_left hx,min_eq_right hy,max_eq_left hy,dist3,dist2,add_comm]
    · refine ⟨isClosed_le c0 c1,?_,?_⟩
      · intro x hx y hy a b ha hb hab
        exact add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)
      · intro x hx y hy
        change x 0 ≤ x 1 at hx
        change y 0 ≤ y 1 at hy
        simp [diag,min_eq_left hx,max_eq_right hx,min_eq_left hy,max_eq_right hy,dist3,dist2]

end

open OMA.S_mo_494950 Set MeasureTheory
noncomputable section

private def slot (i : ℕ) : Set Plane :=
  {x | (i:ℝ) ≤ x 0 ∧ x 0 ≤ i+1 ∧ 0 ≤ x 1 ∧ x 1 ≤ 1}

private theorem closed_slot (i : ℕ) : IsClosed (slot i) := by
  simp only [slot,Set.ofPred_and]
  exact (isClosed_le continuous_const (by fun_prop)).inter
    ((isClosed_le (by fun_prop) continuous_const).inter
      ((isClosed_le continuous_const (by fun_prop)).inter (isClosed_le (by fun_prop) continuous_const)))

private theorem convex_slot (i : ℕ) : Convex ℝ (slot i) := by
  intro x hx y hy a b ha hb hab
  obtain ⟨x0,x1,x2,x3⟩ := hx
  obtain ⟨y0,y1,y2,y3⟩ := hy
  change _ ≤ a*x 0+b*y 0 ∧ a*x 0+b*y 0 ≤ _ ∧ _ ≤ a*x 1+b*y 1 ∧ a*x 1+b*y 1 ≤ _
  refine ⟨?_,?_,by positivity,?_⟩
  · nlinarith [mul_le_mul_of_nonneg_left x0 ha,mul_le_mul_of_nonneg_left y0 hb]
  · nlinarith [mul_le_mul_of_nonneg_left x1 ha,mul_le_mul_of_nonneg_left y1 hb]
  · nlinarith [mul_le_mul_of_nonneg_left x3 ha,mul_le_mul_of_nonneg_left y3 hb]

private theorem box_slots {n : ℕ} (hn : 0<n) : (⋃ i : Fin n, slot i.val)=box n 1 := by
  ext x
  constructor
  · intro hx
    obtain ⟨i,h0,h1,h2,h3⟩ := Set.mem_iUnion.mp hx
    have bound : (i.val:ℝ)+1 ≤ n := by exact_mod_cast i.isLt
    exact box_mem.mpr ⟨⟨(Nat.cast_nonneg _).trans h0,h1.trans bound⟩,h2,h3⟩
  · intro hx
    obtain ⟨i,hi⟩ := cut_mem hn (l:=1) (w:=1) (by norm_num) (by norm_num) x (by simpa using hx)
    obtain ⟨⟨h0,h1⟩,h2,h3⟩ := box_mem.mp hi
    change 0 ≤ x 0-(i.val:ℝ)*1 at h0
    change x 0-(i.val:ℝ)*1 ≤ 1 at h1
    change 0 ≤ x 1-0 at h2
    change x 1-0 ≤ 1 at h3
    exact Set.mem_iUnion.mpr ⟨i,by exact ⟨by linarith,by linarith,by linarith,by linarith⟩⟩

/-- A sequence of unit tiles with matching *ordered* seam maps is one folded
    rectangle. Every point covered by an individual tile is still covered. -/
theorem assemble_tape {n : ℕ} (hn : 0<n) (f : Fin n → Plane → Space)
    (folds : ∀ i,Fold univ (f i))
    (join : ∀ i j : Fin n, j.val=i.val+1 → ∀ t ∈ Icc (0:ℝ) 1, f i (point 1 t)=f j (point 0 t)) :
    ∃ G, Fold (box n 1) G ∧ ∀ i : Fin n, f i '' box 1 1 ⊆ G '' box n 1 := by
  let D (i : Fin n) := slot i.val
  let g (i : Fin n) (x : Plane) := f i (x+shift (-(i.val:ℝ)))
  have localFold (i : Fin n) : Fold (D i) (g i) :=
    cut_fold (folds i) (closed_slot _) (convex_slot _) _ (fun _ _ => trivial)
  have earlier (i j : Fin n) (h : i.val<j.val) (x : Plane) (hi : x ∈ D i) (hj : x ∈ D j) :
      g i x=g j x := by
    obtain ⟨_,imax,lo,up⟩ := hi
    obtain ⟨jmin,_,_,_⟩ := hj
    have distB : (j.val:ℝ) ≤ i.val+1 := jmin.trans imax
    have lim : j.val ≤ i.val+1 := by exact_mod_cast distB
    have next : j.val=i.val+1 := by omega
    have rv : (j.val:ℝ)=i.val+1 := by exact_mod_cast next
    have xi : x+shift (-(i.val:ℝ))=point 1 (x 1) := by
      ext k
      fin_cases k
      · change x 0 + -(i.val:ℝ) = 1
        linarith
      · change x 1 + 0 = x 1
        ring
    have xj : x+shift (-(j.val:ℝ))=point 0 (x 1) := by
      ext k
      fin_cases k
      · change x 0 + -(j.val:ℝ) = 0
        linarith
      · change x 1 + 0 = x 1
        ring
    simpa only [g,xi,xj] using join i j next (x 1) ⟨lo,up⟩
  have seams (i j : Fin n) (x : Plane) (hi : x ∈ D i) (hj : x ∈ D j) : g i x = g j x := by
    rcases lt_trichotomy i.val j.val with h|h|h
    · exact earlier i j h x hi hj
    · rw [Fin.ext h]
    · exact (earlier j i h x hj hi).symm
  obtain ⟨G,hG,agrees⟩ := paste_folds D g (fun i => closed_slot _) localFold seams
  have ds : (⋃ i,D i)=box n 1 := box_slots hn
  refine ⟨G,ds ▸ hG,?_⟩
  intro i y hy
  obtain ⟨x,hx,rfl⟩ := hy
  obtain ⟨⟨xlo,xhi⟩,ylo,yhi⟩ := box_mem.mp hx
  let z := x+shift (i.val:ℝ)
  have hz : z ∈ D i := by
    change (i.val:ℝ) ≤ x 0+i.val ∧ x 0+i.val ≤ i.val+1 ∧ 0 ≤ x 1+0 ∧ x 1+0≤1
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩
  have undo : z+shift (-(i.val:ℝ))=x := by
    ext k
    fin_cases k
    · change (x 0+i.val)+ -(i.val:ℝ)=x 0
      ring
    · change (x 1+0)+0=x 1
      ring
  refine ⟨z,ds ▸ Set.mem_iUnion.mpr ⟨i,hz⟩,?_⟩
  simpa only [g,undo] using agrees i hz

end

open OMA.S_mo_494950 Set
noncomputable section


end

open OMA.S_mo_494950 Set MeasureTheory
noncomputable section

inductive ExitEdge where
  | opposite | atTop | atBottom
  deriving DecidableEq, Repr

private def flat (p : Plane) : Space := triple (p 0) (p 1) 0
private def lowTurn (p : Plane) : Space :=
  triple (min (p 0) (1-p 1)) (1-max (p 0) (1-p 1)) 0

private theorem flat_fold : Fold univ flat := by
  have iso : Isometry flat := Isometry.of_dist_eq (fun x y => by simp [flat,dist3,dist2])
  refine ⟨iso.continuous.continuousOn,{univ},by simp,?_⟩
  intro C hC
  have h : C=univ := Finset.mem_singleton.mp hC
  subst C
  exact ⟨isClosed_univ,convex_univ,fun x _ y _ => iso.dist_eq x y⟩

private theorem low_fold : Fold univ lowTurn := by
  classical
  let C (s : Bool) : Set Plane := if s then {p | p 0 ≤ 1-p 1} else {p | 1-p 1 ≤ p 0}
  have c0 : Continuous (fun p : Plane => p 0) := by fun_prop
  have c1 : Continuous (fun p : Plane => 1-p 1) := by fun_prop
  have cg : Continuous lowTurn := by
    unfold lowTurn triple
    apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
    apply continuous_pi
    intro i
    fin_cases i <;> simp <;> fun_prop
  refine ⟨cg.continuousOn,Finset.univ.image C,?_,?_⟩
  · ext x
    simp [C]
    by_cases h : x 0 ≤ 1-x 1
    · exact Or.inl h
    · exact Or.inr (by linarith)
  · intro D hD
    obtain ⟨s,_,rfl⟩ := Finset.mem_image.mp hD
    cases s
    · refine ⟨isClosed_le c1 c0,?_,?_⟩
      · intro x hx y hy a b ha hb hab
        change 1-x 1 ≤ x 0 at hx
        change 1-y 1 ≤ y 0 at hy
        change 1-(a*x 1+b*y 1) ≤ a*x 0+b*y 0
        nlinarith [mul_le_mul_of_nonneg_left hx ha,mul_le_mul_of_nonneg_left hy hb]
      · intro x hx y hy
        change 1-x 1 ≤ x 0 at hx
        change 1-y 1 ≤ y 0 at hy
        simp only [lowTurn,min_eq_right hx,max_eq_left hx,min_eq_right hy,max_eq_left hy,dist3,dist2]
        congr 1 <;> ring
    · refine ⟨isClosed_le c0 c1,?_,?_⟩
      · intro x hx y hy a b ha hb hab
        change x 0 ≤ 1-x 1 at hx
        change y 0 ≤ 1-y 1 at hy
        change a*x 0+b*y 0 ≤ 1-(a*x 1+b*y 1)
        nlinarith [mul_le_mul_of_nonneg_left hx ha,mul_le_mul_of_nonneg_left hy hb]
      · intro x hx y hy
        change x 0 ≤ 1-x 1 at hx
        change y 0 ≤ 1-y 1 at hy
        simp only [lowTurn,min_eq_left hx,max_eq_right hx,min_eq_left hy,max_eq_right hy,dist3,dist2]
        congr 1 <;> ring

def tileMap : ExitEdge → Plane → Space
  | .opposite => flat
  | .atTop => diag
  | .atBottom => lowTurn

def exitPoint : ExitEdge → ℝ → Space
  | .opposite,t => triple 1 t 0
  | .atTop,t => triple t 1 0
  | .atBottom,t => triple (1-t) 0 0

/-- A square can connect an ordered input edge to any other edge. The
    isometry places it in an arbitrary oriented unit grid square in space. -/
theorem tile_contract (e : ExitEdge) (T : Space → Space) (hT : Isometry T) :
    Fold univ (T ∘ tileMap e) ∧
    (∀ t ∈ Icc (0:ℝ) 1, (T ∘ tileMap e) (point 0 t)=T (triple 0 t 0)) ∧
    (∀ t ∈ Icc (0:ℝ) 1, (T ∘ tileMap e) (point 1 t)=T (exitPoint e t)) := by
  refine ⟨post_fold ?_ hT,?_,?_⟩
  · cases e
    · exact flat_fold
    · exact diagonal_fold
    · exact low_fold
  · intro t ht
    have h := ht.1
    have k := ht.2
    have lo : 0 ≤ 1-t := by linarith
    cases e <;> simp [tileMap,flat,diag,lowTurn,point,h,k,lo,min_eq_left,max_eq_right]
  · intro t ht
    have h := ht.1
    have k := ht.2
    have hi : 1-t ≤ 1 := by linarith
    cases e <;> simp [tileMap,exitPoint,flat,diag,lowTurn,point,h,k,hi,min_eq_right,max_eq_left]

/-- Every point of a flat tile is covered, including its boundary. -/
theorem opposite_covers (T : Space → Space) (s t : ℝ) :
    (T ∘ tileMap .opposite) (point s t)=T (triple s t 0) := rfl

end

open OMA.S_mo_494950 Set
noncomputable section

/-- Similarity of both source and image leaves the isometric-panel condition intact. -/
theorem scale_box {L w m : ℝ} (hm : 0 < m) {g : Plane → Space} (hg : Fold (box L w) g) :
    Fold (box (L/m) (w/m)) (fun x => m⁻¹ • g (m • x)) := by
  classical
  let f (x : Plane) := m • x
  have cf : Continuous f := by unfold f;fun_prop
  have mem (x : Plane) : f x ∈ box L w ↔ x ∈ box (L/m) (w/m) := by
    rw [box_mem,box_mem]
    change (0 ≤ m*x 0 ∧ m*x 0 ≤ L) ∧ (0 ≤ m*x 1 ∧ m*x 1 ≤ w) ↔ _
    simp only [mul_nonneg_iff_of_pos_left hm,le_div_iff₀ hm]
    rw [mul_comm m (x 0),mul_comm m (x 1)]
  obtain ⟨cont,P,covered,good⟩ := hg
  refine ⟨(cont.comp cf.continuousOn (fun x hx => (mem x).mpr hx)).const_smul (m⁻¹),P.image (fun C => f ⁻¹' C),?_,?_⟩
  · ext x
    rw [← mem,covered]
    simp
  · intro C hc
    obtain ⟨A,hin,rfl⟩ := Finset.mem_image.mp hc
    obtain ⟨cl,cv,iso⟩ := good A hin
    refine ⟨cl.preimage cf,?_,?_⟩
    · intro x hx y hy a b ha hb hab
      change m • (a • x + b • y) ∈ A
      rw [smul_add,smul_comm m a,smul_comm m b]
      exact cv hx hy ha hb hab
    · intro x hx y hy
      rw [dist_smul₀,iso _ hx _ hy,dist_smul₀,Real.norm_eq_abs,Real.norm_eq_abs,
        abs_of_pos hm,abs_of_pos (inv_pos.mpr hm)]
      field_simp


end

open OMA.S_mo_494950 Set
noncomputable section

private theorem blend_grid_edge (e : ExitEdge) (t : ℝ) :
    exitPoint e t=AffineMap.lineMap (exitPoint e 0) (exitPoint e 1) t := by
  cases e <;> ext i <;> fin_cases i <;>
    simp [exitPoint,triple,AffineMap.lineMap_apply_module] <;> ring

private theorem blend_input (t : ℝ) :
    triple 0 t 0=AffineMap.lineMap (triple 0 0 0) (triple 0 1 0) t := by
  ext i
  fin_cases i <;> simp [triple,AffineMap.lineMap_apply_module]


end

private theorem square_index (m : ℕ) (hm : 0 < m) (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ m) :
    ∃ i : Fin m, (i.val:ℝ) ≤ x ∧ x ≤ i.val+1 := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases h : (m:ℝ) ≤ x
    · exact ⟨⟨m,Nat.lt_succ_self _⟩,h,by exact_mod_cast h1⟩
    · have hp : 0 < m := by
        by_contra! h'
        have he : m=0 := by omega
        subst m
        exact h (by simpa using h0)
      obtain ⟨i,hi⟩ := ih hp (le_of_not_ge h)
      exact ⟨i.castSucc,hi⟩



open OMA.S_mo_494950 Set
noncomputable section

private def digit (b : Bool) : ℝ := if b then 1 else 0
private def gridPoint (a : Fin 3) (s u v : ℝ) : Space :=
  WithLp.toLp 2 (a.insertNth s ![u,v])

private theorem grid_mix (a : Fin 3) (s u v x y t : ℝ) :
    gridPoint a s ((1-t)*u+t*x) ((1-t)*v+t*y)=
    (1-t) • gridPoint a s u v+t • gridPoint a s x y := by
  ext k
  by_cases hk : k=a
  · subst k
    simp [gridPoint,Fin.insertNth_apply_same] <;> ring
  · obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq hk
    fin_cases j <;> simp [gridPoint,Fin.insertNth_apply_succAbove]

private theorem four_corners {C : Set Space} (cv : Convex ℝ C) (a : Fin 3) (s u v : ℝ)
    (mem : ∀ b c : Bool, gridPoint a s (u+digit b) (v+digit c) ∈ C)
    {x y : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1) :
    gridPoint a s (u+x) (v+y) ∈ C := by
  have row (c : Bool) : gridPoint a s (u+x) (v+digit c) ∈ C := by
    have h := cv (mem false c) (mem true c) (sub_nonneg.mpr hx.2) hx.1 (sub_add_cancel 1 x)
    rw [← grid_mix] at h
    convert! h using 2 <;> (try simp [digit]) <;> ring
  have h := cv (row false) (row true) (sub_nonneg.mpr hy.2) hy.1 (sub_add_cancel 1 y)
  rw [← grid_mix] at h
  convert! h using 2 <;> (try simp [digit]) <;> ring

private theorem convex_tile (T : Space →ᵃⁱ[ℝ] Space) :
    Convex ℝ ((fun p : Plane => T (triple (p 0) (p 1) 0)) '' box 1 1) := by
  intro u hu v hv a b ha hb hab
  obtain ⟨p,hp,rfl⟩ := hu
  obtain ⟨q,hq,rfl⟩ := hv
  refine ⟨a • p+b • q,box_convex 1 1 hp hq ha hb hab,?_⟩
  have id : triple ((a • p+b • q) 0) ((a • p+b • q) 1) 0 =
      a • triple (p 0) (p 1) 0 + b • triple (q 0) (q 1) 0 := by
    ext j
    fin_cases j <;> simp [triple]
  change T (triple ((a • p+b • q) 0) ((a • p+b • q) 1) 0) = a • T (triple (p 0) (p 1) 0) + b • T (triple (q 0) (q 1) 0)
  rw [id]
  have ab : a=1-b := by linarith
  rw [ab,← AffineMap.lineMap_apply_module,← AffineMap.lineMap_apply_module]
  exact T.toAffineMap.apply_lineMap _ _ _

private theorem grid_cover {m : ℕ} (hm : 0 < m) {n : ℕ}
    (e : Fin n → ExitEdge) (T : Fin n → Space →ᵃⁱ[ℝ] Space)
    (tiles : ∀ (a : Fin 3) (b : Bool) (i j : Fin m), ∃ z : Fin n, e z=.opposite ∧
       ∀ c d : Bool, ∃ p q : Bool, T z (triple (digit p) (digit q) 0)=
         gridPoint a (if b then m else 0) ((i.val:ℝ)+digit c) ((j.val:ℝ)+digit d)) :
    ∀ y ∈ surface, ∃ z, e z=.opposite ∧ ∃ s ∈ Icc (0:ℝ) 1, ∃ t ∈ Icc (0:ℝ) 1,
      T z (triple s t 0)=(m:ℝ) • y := by
  intro y hy
  obtain ⟨unit,a,ha⟩ := hy
  let b := decide (y a=1)
  let X := (m:ℝ)*y (a.succAbove 0)
  let Y := (m:ℝ)*y (a.succAbove 1)
  have pick (j : Fin 2) := square_index m hm ((m:ℝ)*y (a.succAbove j))
    (mul_nonneg (by positivity) (unit _).1)
    (by simpa using mul_le_mul_of_nonneg_left (unit (a.succAbove j)).2 (show (0:ℝ) ≤ m by positivity))
  obtain ⟨i,ilo,ihi⟩ := pick 0
  obtain ⟨j,jlo,jhi⟩ := pick 1
  obtain ⟨z,kind,atCorner⟩ := tiles a b i j
  let C := (fun p : Plane => T z (triple (p 0) (p 1) 0)) '' box 1 1
  have bounds (c : Bool) : digit c ∈ Icc (0:ℝ) 1 := by cases c <;> norm_num [digit]
  have hit (c d : Bool) : gridPoint a (if b then m else 0) ((i.val:ℝ)+digit c) ((j.val:ℝ)+digit d) ∈ C := by
    obtain ⟨p,q,eq⟩ := atCorner c d
    exact ⟨point (digit p) (digit q),box_mem.mpr ⟨bounds p,bounds q⟩,eq⟩
  change (i.val:ℝ) ≤ X at ilo
  change X ≤ i.val+1 at ihi
  change (j.val:ℝ) ≤ Y at jlo
  change Y ≤ j.val+1 at jhi
  have h := four_corners (convex_tile (T z)) a (if b then m else 0) (i.val:ℝ) (j.val:ℝ) hit
    (x:=X-i.val) (y:=Y-j.val) ⟨by linarith,by linarith⟩ ⟨by linarith,by linarith⟩
  have rep : gridPoint a (if b then m else 0) X Y=(m:ℝ) • y := by
    ext k
    by_cases hk : k=a
    · subst k
      rcases ha with hh|hh <;> simp [gridPoint,Fin.insertNth_apply_same,b,hh]
    · obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq hk
      fin_cases k <;> simp [gridPoint,Fin.insertNth_apply_succAbove,X,Y]
  rw [show (i.val:ℝ)+(X-i.val)=X by ring,show (j.val:ℝ)+(Y-j.val)=Y by ring,rep] at h
  obtain ⟨p,hp,eq⟩ := h
  have ph := box_mem.mp hp
  exact ⟨z,kind,p 0,ph.1,p 1,ph.2,eq⟩


end

open OMA.S_mo_494950 Set
noncomputable section

/-- An oriented unit grid square is placed by a signed coordinate permutation
    and an integer translation. Its restriction to z=0 determines the tile. -/
structure GridFrame where
  axis : Equiv.Perm (Fin 3)
  flip : Fin 3 → Bool
  offset : Fin 3 → ℤ

abbrev Vertex := Fin 3 → ℤ

private def signed {α : Type*} [Neg α] (b : Bool) (x : α) : α := if b then -x else x

def GridFrame.act (F : GridFrame) (v : Vertex) : Vertex :=
  fun j => F.offset j + signed (F.flip j) (v (F.axis j))

private def asSpace (p : Vertex) : Space := WithLp.toLp 2 fun j => (p j : ℝ)

private def GridFrame.linearPart (F : GridFrame) : Space →ₗ[ℝ] Space where
  toFun x := WithLp.toLp 2 fun j => signed (F.flip j) (x (F.axis j))
  map_add' x y := by
    ext j
    cases h : F.flip j <;> simp [signed,h] <;> ring
  map_smul' r x := by
    ext j
    cases h : F.flip j <;> simp [signed,h] <;> ring

private def GridFrame.rotation (F : GridFrame) : Space →ₗᵢ[ℝ] Space where
  toLinearMap := F.linearPart
  norm_map' x := by
    rw [EuclideanSpace.norm_eq,EuclideanSpace.norm_eq]
    congr 1
    calc
      _ = ∑ j : Fin 3, ‖x (F.axis j)‖^2 := by
        apply Finset.sum_congr rfl
        intro j _
        cases h : F.flip j <;> simp [GridFrame.linearPart,signed,h]
      _ = _ := Equiv.sum_comp F.axis (fun j => ‖x j‖^2)

private def GridFrame.placement (F : GridFrame) : Space →ᵃⁱ[ℝ] Space :=
  (AffineIsometryEquiv.constVAdd ℝ Space (asSpace F.offset)).toAffineIsometry.comp F.rotation.toAffineIsometry

private theorem GridFrame.realizes (F : GridFrame) (p : Vertex) :
    F.placement (asSpace p)=asSpace (F.act p) := by
  ext j
  change (F.offset j:ℝ) + signed (F.flip j) (p (F.axis j):ℝ) =
      ((F.offset j + signed (F.flip j) (p (F.axis j)) : ℤ):ℝ)
  cases h : F.flip j <;> simp [h,signed]

def bitZ (b : Bool) : ℤ := if b then 1 else 0
def inputVertex (b : Bool) : Vertex := ![0,bitZ b,0]
def faceVertex (b c : Bool) : Vertex := ![bitZ b,bitZ c,0]
def exitVertex : ExitEdge → Bool → Vertex
  | .opposite,b => ![1,bitZ b,0]
  | .atTop,b => ![bitZ b,1,0]
  | .atBottom,b => ![1-bitZ b,0,0]

def gridVertex (m : ℕ) (a : Fin 3) (side : Bool) (i j : Fin m) (c d : Bool) : Vertex :=
  a.insertNth (if side then m else 0) ![(i.val:ℤ)+bitZ c,(j.val:ℤ)+bitZ d]

private theorem realInput (b : Bool) : asSpace (inputVertex b)=triple 0 (digit b) 0 := by
  cases b <;> ext j <;> fin_cases j <;> simp [asSpace,inputVertex,triple,digit,bitZ]

private theorem realFace (b c : Bool) : asSpace (faceVertex b c)=triple (digit b) (digit c) 0 := by
  cases b <;> cases c <;> ext j <;> fin_cases j <;> simp [asSpace,faceVertex,triple,digit,bitZ]

private theorem realExit (e : ExitEdge) (b : Bool) : asSpace (exitVertex e b)=exitPoint e (digit b) := by
  cases e <;> cases b <;> ext j <;> fin_cases j <;> simp [asSpace,exitVertex,exitPoint,triple,digit,bitZ]

private theorem realGrid (m : ℕ) (a : Fin 3) (b : Bool) (i j : Fin m) (c d : Bool) :
    asSpace (gridVertex m a b i j c d) =
      gridPoint a (if b then m else 0) ((i.val:ℝ)+digit c) ((j.val:ℝ)+digit d) := by
  ext k
  by_cases hk : k=a
  · subst k
    cases b <;> simp [asSpace,gridVertex,gridPoint,Fin.insertNth_apply_same]
  · obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq hk
    fin_cases k <;> cases c <;> cases d <;> simp [asSpace,gridVertex,gridPoint,Fin.insertNth_apply_succAbove,digit,bitZ]


end

open OMA.S_mo_494950 Set
noncomputable section
/-- One certified mesh gives an unconditional feasible area for every
    positive sheet count, without an asymptotic argument. -/
theorem feasible_from_layout {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (e : Fin n → ExitEdge) (F : Fin n → GridFrame)
    (seams : ∀ i j : Fin n, j.val=i.val+1 → ∀ b : Bool,
      (F i).act (exitVertex (e i) b)=(F j).act (inputVertex b))
    (tiles : ∀ (a : Fin 3) (b : Bool) (i j : Fin m), ∃ z : Fin n, e z=.opposite ∧
      ∀ c d : Bool, ∃ p q : Bool, (F z).act (faceVertex p q)=gridVertex m a b i j c d)
    {r : ℕ} (hr : 0 < r) : (n:ℝ)/((m:ℝ)^2*r) ∈ feasible r := by
  let T (i : Fin n) := (F i).placement
  let f (i : Fin n) := (T i) ∘ tileMap (e i)
  have tile (i : Fin n) := tile_contract (e i) (T i) (T i).isometry
  have matchEdges (i j : Fin n) (adj : j.val=i.val+1) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      f i (point 1 t)=f j (point 0 t) := by
    have full (b : Bool) := congrArg asSpace (seams i j adj b)
    simp_rw [← GridFrame.realizes,realExit,realInput] at full
    have lo : T i (exitPoint (e i) 0)=T j (triple 0 0 0) := by simpa [T,digit] using full false
    have hi : T i (exitPoint (e i) 1)=T j (triple 0 1 0) := by simpa [T,digit] using full true
    change ((T i) ∘ tileMap (e i)) _=((T j) ∘ tileMap (e j)) _
    rw [(tile i).2.2 t ht,(tile j).2.1 t ht,blend_grid_edge (e i) t,blend_input t]
    change (T i).toAffineMap _=(T j).toAffineMap _
    rw [AffineMap.apply_lineMap,AffineMap.apply_lineMap]
    change AffineMap.lineMap (T i _) (T i _) t=AffineMap.lineMap (T j _) (T j _) t
    rw [lo,hi]
  have cells (a : Fin 3) (b : Bool) (i j : Fin m) := tiles a b i j
  have hits := grid_cover hm e T (by
    intro a b i j
    obtain ⟨z,h,cert⟩ := cells a b i j
    refine ⟨z,h,?_⟩
    intro c d
    obtain ⟨p,q,hp⟩ := cert c d
    exact ⟨p,q,by simpa only [T,← GridFrame.realizes,realFace,realGrid] using congrArg asSpace hp⟩)
  obtain ⟨G,hG,contains⟩ := assemble_tape hn f (fun i => (tile i).1) matchEdges
  have mp : 0 < (m:ℝ) := by exact_mod_cast hm
  have np : 0 < (n:ℝ) := by exact_mod_cast hn
  have rp : 0 < (r:ℝ) := by exact_mod_cast hr
  let L := (n:ℝ)/(m:ℝ)
  let l := L/r
  let H := fun x : Plane => (m:ℝ)⁻¹ • G ((m:ℝ) • x)
  have eqL : (r:ℝ)*l=L := by dsimp [l];field_simp
  have hg : Fold (box (r*l) (1/(m:ℝ))) H := eqL ▸ scale_box mp hG
  have cov : surface ⊆ H '' box (r*l) (1/(m:ℝ)) := by
    rw [eqL]
    intro y hy
    obtain ⟨i,ei,s,hs,t,ht,hit⟩ := hits y hy
    have target : (m:ℝ) • y ∈ f i '' box 1 1 := by
      refine ⟨point s t,box_mem.mpr ⟨hs,ht⟩,?_⟩
      change ((T i) ∘ tileMap (e i)) _=_
      rw [ei,opposite_covers]
      exact hit
    obtain ⟨x,hx,gx⟩ := contains i target
    refine ⟨(m:ℝ)⁻¹ • x,?_,?_⟩
    · obtain ⟨⟨u,U⟩,v,V⟩ := box_mem.mp hx
      apply box_mem.mpr
      change (0 ≤ (m:ℝ)⁻¹*x 0 ∧ (m:ℝ)⁻¹*x 0 ≤ n/m) ∧ (0 ≤ (m:ℝ)⁻¹*x 1 ∧ (m:ℝ)⁻¹*x 1 ≤ 1/m)
      simp only [div_eq_inv_mul]
      exact ⟨⟨by positivity,mul_le_mul_of_nonneg_left U (inv_nonneg.mpr mp.le)⟩,
        by positivity,mul_le_mul_of_nonneg_left V (inv_nonneg.mpr mp.le)⟩
    · simp [H,smul_smul,mp.ne',gx]
  have ok := congruent_pieces hr (l:=l) (w:=1/(m:ℝ)) (g:=H)
    (by dsimp [l,L];positivity) (by positivity) hg cov
  convert! ok using 1
  dsimp [l,L]
  field_simp <;> ring


end
end CubeStrip


namespace CubeStrip
namespace Routes

abbrev Corner := Bool × Bool
abbrev Symmetry := Bool × Bool × Bool

def corner (p : Corner) : Vertex := faceVertex p.1 p.2

def sideVertex (s : Fin 4) (b : Bool) : Corner :=
  ![(false,b),(true,b),(b,false),(b,true)] s

def opposite (s : Fin 4) : Fin 4 := ![1,0,3,2] s

private def mode (s : Fin 3) : ExitEdge := ![.opposite,.atTop,.atBottom] s
private def outCorner : ExitEdge → Bool → Corner
  | .opposite,b => (true,b)
  | .atTop,b => (b,true)
  | .atBottom,b => (!b,false)

private def transform (w : Symmetry) (p : Corner) : Corner :=
  let q := if w.1 then (p.2,p.1) else p
  (q.1 ^^ w.2.1,q.2 ^^ w.2.2)

private theorem choose_tile : ∀ s t : Fin 4, s≠t → ∀ d : Bool,
    ∃ (e : Fin 3) (w : Symmetry) (h : Bool),
      (∀ b : Bool, transform w (false,b)=sideVertex s (b ^^ d)) ∧
      (∀ b : Bool, transform w (outCorner (mode e) b)=sideVertex t (b ^^ h)) ∧
      (t=opposite s → mode e=.opposite) := by decide

private theorem onto : ∀ w : Symmetry, ∀ p : Corner, ∃ q, transform w q=p := by decide

private def localFrame (w : Symmetry) : GridFrame :=
  ⟨if w.1 then Equiv.swap (0:Fin 3) 1 else Equiv.refl _,
   ![w.2.1,w.2.2,false],![bitZ w.2.1,bitZ w.2.2,0]⟩

private theorem local_act : ∀ (w : Symmetry) (p : Corner),
    (localFrame w).act (corner p)=corner (transform w p) := by decide

private theorem enter_act : ∀ b : Bool, inputVertex b=corner (false,b) := by decide
private theorem exit_act (e : ExitEdge) : ∀ b : Bool, exitVertex e b=corner (outCorner e b) := by
  cases e <;> decide

private def composeFrame (F G : GridFrame) : GridFrame :=
  ⟨F.axis.trans G.axis,fun j => F.flip j ^^ G.flip (F.axis j),F.act G.offset⟩

private theorem act_comp (F G : GridFrame) (p : Vertex) :
    (composeFrame F G).act p=F.act (G.act p) := by
  funext j
  change F.offset j + (if F.flip j then -G.offset (F.axis j) else G.offset (F.axis j)) +
      (if F.flip j ^^ G.flip (F.axis j) then -p (G.axis (F.axis j)) else p (G.axis (F.axis j))) =
    F.offset j + (if F.flip j then -(G.offset (F.axis j)+(if G.flip (F.axis j) then -p (G.axis (F.axis j)) else p (G.axis (F.axis j)))) else
      G.offset (F.axis j)+(if G.flip (F.axis j) then -p (G.axis (F.axis j)) else p (G.axis (F.axis j))))
  cases a : F.flip j <;> cases b : G.flip (F.axis j) <;> simp [a,b] <;> omega

structure Cell (m : ℕ) where
  normal : Fin 3
  side : Bool
  col : Fin m
  row : Fin m
  deriving DecidableEq

def Cell.vertex {m : ℕ} (c : Cell m) (p : Corner) : Vertex :=
  gridVertex m c.normal c.side c.col c.row p.1 p.2

private def insertPerm (a : Fin 3) : Equiv.Perm (Fin 3) :=
  ![(Equiv.swap (0:Fin 3) 1).trans (Equiv.swap (1:Fin 3) 2),Equiv.swap (1:Fin 3) 2,Equiv.refl _] a

private def Cell.frame {m : ℕ} (c : Cell m) : GridFrame :=
  ⟨insertPerm c.normal,fun _ => false,c.vertex (false,false)⟩

private theorem Cell.realizes {m : ℕ} (c : Cell m) (p : Corner) :
    c.frame.act (corner p)=c.vertex p := by
  rcases c with ⟨a,b,i,j⟩
  rcases p with ⟨u,v⟩
  funext k
  fin_cases a <;> fin_cases k <;>
    simp [Cell.frame,GridFrame.act,insertPerm,Cell.vertex,corner,faceVertex,gridVertex,bitZ,
      Fin.insertNth,Equiv.swap_apply_def] <;> rfl

structure Step (m : ℕ) where
  cell : Cell m
  enterSide : Fin 4
  leaveSide : Fin 4
  different : enterSide≠leaveSide

def Step.entry {m : ℕ} (s : Step m) (b : Bool) := s.cell.vertex (sideVertex s.enterSide b)
def Step.exit {m : ℕ} (s : Step m) (b : Bool) := s.cell.vertex (sideVertex s.leaveSide b)

private theorem compile_step {m : ℕ} (s : Step m) (d : Bool) :
    ∃ (e : ExitEdge) (F : GridFrame) (h : Bool),
      (∀ b : Bool, F.act (inputVertex b)=s.entry (b ^^ d)) ∧
      (∀ b : Bool, F.act (exitVertex e b)=s.exit (b ^^ h)) ∧
      (s.leaveSide=opposite s.enterSide → e=.opposite) ∧
      ∀ p : Corner, ∃ q : Corner, F.act (corner q)=s.cell.vertex p := by
  obtain ⟨e,w,h,ent,out,flat⟩ := choose_tile s.enterSide s.leaveSide s.different d
  refine ⟨mode e,composeFrame s.cell.frame (localFrame w),h,?_,?_,flat,?_⟩
  · intro b
    rw [enter_act,act_comp,local_act,ent,Cell.realizes]
    rfl
  · intro b
    rw [exit_act,act_comp,local_act,out,Cell.realizes]
    rfl
  · intro p
    obtain ⟨q,hq⟩ := onto w p
    exact ⟨q,by rw [act_comp,local_act,hq,Cell.realizes]⟩

/-- Orient the seams successively along a finite path. The route data need
    only specify physical edges; each transition may reverse their labels. -/
theorem compile_route {m n : ℕ} (hn : 0<n) (steps : Fin n → Step m)
    (join : ∀ i j : Fin n, j.val=i.val+1 → ∃ r : Bool, ∀ b : Bool,
      (steps i).exit b=(steps j).entry (b ^^ r))
    (flat : ∀ c : Cell m, ∃ i : Fin n, (steps i).cell=c ∧
      (steps i).leaveSide=opposite (steps i).enterSide) :
    ∃ (e : Fin n → ExitEdge) (F : Fin n → GridFrame),
      (∀ i j : Fin n, j.val=i.val+1 → ∀ b : Bool,
        (F i).act (exitVertex (e i) b)=(F j).act (inputVertex b)) ∧
      (∀ (a : Fin 3) (b : Bool) (i j : Fin m), ∃ z : Fin n, e z=.opposite ∧
        ∀ c d : Bool, ∃ p q : Bool, (F z).act (faceVertex p q)=gridVertex m a b i j c d) := by
  classical
  choose kind frame result inEdge outEdge straight vertices using
    fun (i : Fin n) (d : Bool) => compile_step (steps i) d
  let idx (t : ℕ) : Fin n := ⟨t%n,Nat.mod_lt t hn⟩
  have idx_ok (i : Fin n) : idx i.val=i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
  have jump (t : ℕ) : ∃ r : Bool, t+1<n → ∀ b : Bool,
      (steps (idx t)).exit b=(steps (idx (t+1))).entry (b ^^ r) := by
    by_cases h : t+1<n
    · have ht : t<n := by omega
      have eq : (idx (t+1)).val=(idx t).val+1 := by
        change (t+1)%n=t%n+1
        rw [Nat.mod_eq_of_lt h,Nat.mod_eq_of_lt ht]
      obtain ⟨r,hr⟩ := join _ _ eq
      exact ⟨r,fun _ => hr⟩
    · exact ⟨false,fun h' => (h h').elim⟩
  choose switch flip_rule using jump
  let dir : ℕ → Bool := Nat.rec false (fun t b => result (idx t) b ^^ switch t)
  refine ⟨fun i => kind i (dir i.val),fun i => frame i (dir i.val),?_,?_⟩
  · intro i j adj b
    rw [outEdge,inEdge]
    have lim : i.val+1<n := adj ▸ j.isLt
    have hx := flip_rule i.val lim (b ^^ result i (dir i.val))
    rw [idx_ok,← adj,idx_ok] at hx
    have next : dir j.val=(result i (dir i.val) ^^ switch i.val) := by
      rw [adj]
      change (result (idx i.val) (dir i.val) ^^ switch i.val)=_
      rw [idx_ok]
    rw [next,← Bool.xor_assoc]
    exact hx
  · intro a b i j
    obtain ⟨z,pointAt,passes⟩ := flat ⟨a,b,i,j⟩
    refine ⟨z,straight _ _ passes,?_⟩
    intro c d
    obtain ⟨p,hp⟩ := vertices z (dir z.val) (c,d)
    refine ⟨p.1,p.2,?_⟩
    simpa [corner,pointAt,Cell.vertex] using hp

end Routes
end CubeStrip

theorem OMA.solution : OMA.R_mo_494950_R1_H2_R1.H2 := by
  intro m n hm hn walk r hr
  obtain ⟨cells,enter,leave,distinct,join,visit⟩ := walk
  let steps (i : Fin n) : CubeStrip.Routes.Step m :=
    ⟨⟨(cells i).1,(cells i).2.1,(cells i).2.2.1,(cells i).2.2.2⟩,enter i,leave i,distinct i⟩
  have joined (i j : Fin n) (adj : j.val=i.val+1) :
      ∃ b : Bool, ∀ d : Bool, (steps i).exit d=(steps j).entry (d ^^ b) := join i j adj
  have flat (c : CubeStrip.Routes.Cell m) :
      ∃ i : Fin n, (steps i).cell=c ∧
        (steps i).leaveSide=CubeStrip.Routes.opposite (steps i).enterSide := by
    obtain ⟨a,b,u,v⟩ := c
    obtain ⟨i,pos,which⟩ := visit (a,b,u,v)
    refine ⟨i,?_,which⟩
    change (⟨(cells i).1,(cells i).2.1,(cells i).2.2.1,(cells i).2.2.2⟩ : CubeStrip.Routes.Cell m)=_
    rw [pos]
  obtain ⟨e,F,seams,hits⟩ := CubeStrip.Routes.compile_route hn steps joined flat
  exact CubeStrip.feasible_from_layout hm hn e F seams hits hr
