import OMAReductions.R_Erdos101_erdos_101_R3_H2_R1_H2_R3_H2_R3_H3_R1_H2_R1_H4_R1_H3_R1
/-! # Packing a two-row family with four injective companion maps -/
-- Credit: @Aranduil
open Finset
open scoped Classical
namespace Erdos101Packing
private theorem fiber {α τ : Type*} [DecidableEq α] (Y : Finset α) (f : α→τ) (inj : Function.Injective f) (z : τ) :
    (Y.filter (fun y=>f y=z)).card≤1 := by
  apply Finset.card_le_one.mpr
  intro a ha b hb
  exact inj ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm)

theorem pack {α β γ : Type*} [DecidableEq α] (c₀ c₁ : α→β) (d₀ d₁ : α→γ)
    (ic₀ : Function.Injective c₀) (ic₁ : Function.Injective c₁)
    (id₀ : Function.Injective d₀) (id₁ : Function.Injective d₁)
    (cx : ∀ x,c₀ x≠c₁ x) (dx : ∀ x,d₀ x≠d₁ x) (Y : Finset α) :
    ∃ S⊆Y,Y.card≤5*S.card ∧ ∀ x∈S,∀ y∈S,c₀ x≠c₁ y ∧ d₀ x≠d₁ y := by
  classical
  induction Y using Finset.strongInductionOn with
  | _ Y ih =>
    by_cases np : Y.Nonempty
    · obtain ⟨x,hx⟩ := np
      let F (f : α→β) (z : β) := Y.filter (fun y=>f y=z)
      let G (f : α→γ) (z : γ) := Y.filter (fun y=>f y=z)
      let bad := {x} ∪ F c₀ (c₁ x) ∪ F c₁ (c₀ x) ∪ G d₀ (d₁ x) ∪ G d₁ (d₀ x)
      have small : bad.card≤5 := by
        dsimp only [bad]
        have h1 := Finset.card_union_le ({x}:Finset α) (F c₀ (c₁ x))
        have h2 := Finset.card_union_le ({x} ∪ F c₀ (c₁ x)) (F c₁ (c₀ x))
        have h3 := Finset.card_union_le ({x} ∪ F c₀ (c₁ x) ∪ F c₁ (c₀ x)) (G d₀ (d₁ x))
        have h4 := Finset.card_union_le ({x} ∪ F c₀ (c₁ x) ∪ F c₁ (c₀ x) ∪ G d₀ (d₁ x)) (G d₁ (d₀ x))
        have a : (F c₀ (c₁ x)).card≤1 := fiber Y c₀ ic₀ (c₁ x)
        have b : (F c₁ (c₀ x)).card≤1 := fiber Y c₁ ic₁ (c₀ x)
        have c : (G d₀ (d₁ x)).card≤1 := fiber Y d₀ id₀ (d₁ x)
        have d : (G d₁ (d₀ x)).card≤1 := fiber Y d₁ id₁ (d₀ x)
        rw [Finset.card_singleton] at h1
        omega
      have xb : x∈bad := by simp [bad]
      have inside : bad⊆Y := by
        intro z hz
        simp only [bad,F,G,Finset.mem_union,Finset.mem_singleton,Finset.mem_filter] at hz
        rcases hz with ((((rfl|h)|h)|h)|h)
        · exact hx
        all_goals exact h.1
      have proper : Y\bad ⊂ Y := by
        refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.sdiff_subset,?_⟩
        intro eq
        have : x∈Y\bad := by rw [eq];exact hx
        exact (Finset.mem_sdiff.mp this).2 xb
      obtain ⟨S,sub,num,cross⟩ := ih (Y\bad) proper
      have safe (u) (hu : u∈S) := Finset.mem_sdiff.mp (sub hu)
      have avoid (u) (hu : u∈S) : u≠x ∧ c₀ u≠c₁ x ∧ c₁ u≠c₀ x ∧ d₀ u≠d₁ x ∧ d₁ u≠d₀ x := by
        have neg := (safe u hu).2
        simpa [bad,F,G,(safe u hu).1,not_or] using neg
      have xs : x∉S := fun h=> (safe x h).2 xb
      refine ⟨insert x S,Finset.insert_subset hx (sub.trans Finset.sdiff_subset),?_,?_⟩
      · rw [Finset.card_insert_of_notMem xs,Finset.card_sdiff_of_subset inside] at *
        omega
      · intro u hu v hv
        rcases Finset.mem_insert.mp hu with ux|us
        · subst u
          rcases Finset.mem_insert.mp hv with vx|vs
          · subst v;exact ⟨cx _,dx _⟩
          · exact ⟨Ne.symm (avoid v vs).2.2.1,Ne.symm (avoid v vs).2.2.2.2⟩
        · rcases Finset.mem_insert.mp hv with vx|vs
          · subst v;exact ⟨(avoid u us).2.1,(avoid u us).2.2.2.1⟩
          · exact cross u us v vs
    · refine ⟨∅,Finset.empty_subset _,?_,?_⟩
      · simp [Finset.not_nonempty_iff_eq_empty.mp np]
      · simp
end Erdos101Packing

open Finset EuclideanGeometry
open scoped EuclideanGeometry Classical
noncomputable section
namespace Erdos101Packing

private theorem eq_lines {V : Finset ℝ²} {L M : AffineSubspace ℝ ℝ²} {a b : ℝ²}
    (l : L∈linesWithPointsFor 4 (V:Set ℝ²)) (m : M∈linesWithPointsFor 4 (V:Set ℝ²))
    (al : a∈L) (bl : b∈L) (am : a∈M) (bm : b∈M) (ne : a≠b) : L=M :=
  (OMA.R_Erdos101_erdos_101_R3_H2_R1_H2_R3.line_eq_of_mem_linesWithPointsFor l al bl ne).symm.trans
   (OMA.R_Erdos101_erdos_101_R3_H2_R1_H2_R3.line_eq_of_mem_linesWithPointsFor m am bm ne)

private theorem row_map (V Y Z N : Finset ℝ²) (u : ℝ²) (sub : N⊆Y) (uz : u∉Z)
    (info : ∀ i:N,let L:=line[ℝ,u,(i:ℝ²)]
      L∈linesWithPointsFor 4 (V:Set ℝ²) ∧ (Y.filter (fun p=>p∈L)).card=1 ∧ (Z.filter (fun p=>p∈L)).card=1) :
    ∃ f : N→ℝ²,Function.Injective f ∧ ∀ i,f i∈Z ∧ f i∈line[ℝ,u,(i:ℝ²)] := by
  classical
  have exists_comp (i : N) : ∃ z:ℝ²,z∈Z ∧ z∈line[ℝ,u,(i:ℝ²)] := by
    obtain ⟨z,hz⟩ := Finset.card_pos.mp (show 0<(Z.filter (fun p=>p∈line[ℝ,u,(i:ℝ²)])).card by rw [(info i).2.2];decide)
    exact ⟨z,Finset.mem_filter.mp hz⟩
  choose f hf using exists_comp
  refine ⟨f,?_,hf⟩
  intro i j eq
  have ne : u≠f i := fun e=>uz (e ▸ (hf i).1)
  have lines := eq_lines (info i).1 (info j).1 (left_mem_affineSpan_pair ℝ u (i:ℝ²)) (hf i).2
    (left_mem_affineSpan_pair ℝ u (j:ℝ²)) (show f i∈line[ℝ,u,(j:ℝ²)] by rw [eq];exact (hf j).2) ne
  exact Subtype.ext (Finset.card_le_one.mp (info j).2.1.le _ (Finset.mem_filter.mpr ⟨sub i.property,lines ▸ right_mem_affineSpan_pair ℝ u (i:ℝ²)⟩)
    _ (Finset.mem_filter.mpr ⟨sub j.property,right_mem_affineSpan_pair ℝ u (j:ℝ²)⟩))

private theorem cross_column {V A Y Z N : Finset ℝ²} {u v : ℝ²} (au : u∈A) (av : v∈A) (uv : u≠v)
    (sub : N⊆Y) (yz : Disjoint Y Z)
    (ru : ∀ i:N,line[ℝ,u,(i:ℝ²)]∈linesWithPointsFor 4 (V:Set ℝ²))
    (rv : ∀ i:N,line[ℝ,v,(i:ℝ²)]∈linesWithPointsFor 4 (V:Set ℝ²))
    (one : ∀ i:N,(A.filter (fun p=>p∈line[ℝ,v,(i:ℝ²)])).card=1)
    {f g : N→ℝ²} (hf : ∀ i,f i∈Z ∧ f i∈line[ℝ,u,(i:ℝ²)])
    (hg : ∀ i,g i∈Z ∧ g i∈line[ℝ,v,(i:ℝ²)]) : ∀ i, f i≠g i := by
  intro i eq
  have ne : (i:ℝ²)≠f i := fun e=>Finset.disjoint_left.mp yz (sub i.property) (e ▸ (hf i).1)
  have ll := eq_lines (ru i) (rv i) (right_mem_affineSpan_pair ℝ u (i:ℝ²)) (hf i).2
    (right_mem_affineSpan_pair ℝ v (i:ℝ²)) (show f i∈line[ℝ,v,(i:ℝ²)] by rw [eq];exact (hg i).2) ne
  exact uv (Finset.card_le_one.mp (one i).le _ (Finset.mem_filter.mpr ⟨au,ll ▸ left_mem_affineSpan_pair ℝ u (i:ℝ²)⟩)
    _ (Finset.mem_filter.mpr ⟨av,left_mem_affineSpan_pair ℝ v (i:ℝ²)⟩))

end Erdos101Packing
open Erdos101Packing

/- A sharp rational example for the two-row extraction
Homogeneous coordinates (X,Y,W) represent the affine rational point (X/W,Y/W).
Labels 0,1 are the centers. The next three sets of five labels are the neighbors,
the first auxiliary color and the second auxiliary color. -/
namespace Erdos101Sharp
open Finset
def pts : Fin 17 → ℤ×ℤ×ℤ := ![(0,1,1),(1,0,1),(1,2,4),(3,5,9),(7,11,19),(17,23,41),
  (29,43,73),(1,5,7),(3,11,15),(7,23,31),(17,43,61),(29,2,32),
  (1,11,13),(3,23,27),(7,43,51),(17,2,20),(29,5,35)]

def det (p q r : ℤ×ℤ×ℤ) : ℤ :=
  p.1*(q.2.1*r.2.2-q.2.2*r.2.1)+p.2.1*(q.2.2*r.1-q.1*r.2.2)+p.2.2*(q.1*r.2.1-q.2.1*r.1)
def lineContains (i j k : Fin 17) : Bool := det (pts i) (pts j) (pts k)==0
def y (i : Fin 5) : Fin 17 := ⟨2+i.val,by omega⟩
def c (i : Fin 5) : Fin 17 := ⟨7+i.val,by omega⟩
def d (i : Fin 5) : Fin 17 := ⟨12+i.val,by omega⟩

/-- All 17 homogeneous points are affine and pairwise distinct as rational points. -/
theorem affine_distinct :
    (∀ i,0<(pts i).2.2) ∧ ∀ i j,i≠j →
    (pts i).1*(pts j).2.2≠(pts j).1*(pts i).2.2 ∨
    (pts i).2.1*(pts j).2.2≠(pts j).2.1*(pts i).2.2 := by decide

/-- Every indicated center-neighbor line has exactly the four indicated labels. -/
theorem row_pattern : ∀ i : Fin 5,∀ z : Fin 17,
    (lineContains 0 (y i) z=true ↔ z=0 ∨ z=y i ∨ z=c i ∨ z=d i) ∧
    (lineContains 1 (y i) z=true ↔ z=1 ∨ z=y i ∨ z=c (i-1) ∨ z=d (i-2)) := by decide

/-- The example admits at most one clean column out of five. -/
theorem one_column (S : Finset (Fin 5))
    (h : ∀ i∈S,∀ j∈S,c i≠c (j-1) ∧ d i≠d (j-2)) : S.card≤1 := by
  have cycle : ∀ i j : Fin 5,i=j ∨ c i=c (j-1) ∨ c j=c (i-1) ∨ d i=d (j-2) ∨ d j=d (i-2) := by decide
  apply Finset.card_le_one.mpr
  intro i hi j hj
  have a := h i hi j hj
  have b := h j hj i hi
  rcases cycle i j with eq|e|e|e|e
  · exact eq
  · exact (a.1 e).elim
  · exact (b.1 e).elim
  · exact (a.2 e).elim
  · exact (b.2 e).elim

set_option maxHeartbeats 4000000 in
/-- No five labels are collinear. All pairs of labels are tested by integer determinants. -/
theorem no_five : ∀ i j : Fin 17,i≠j → ((Finset.univ : Finset (Fin 17)).filter (fun k=>lineContains i j k=true)).card≤4 := by
  decide
open EuclideanGeometry
abbrev Plane := EuclideanSpace ℝ (Fin 2)
noncomputable def point (i : Fin 17) : Plane :=
  !₂[(pts i).1/(pts i).2.2,(pts i).2.1/(pts i).2.2]

private theorem cross_criterion (a b c : Plane) (ne : b 0-a 0≠0) :
    c∈line[ℝ,a,b] ↔ (c 1-a 1)*(b 0-a 0)=(c 0-a 0)*(b 1-a 1) := by
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
  have coord (t : ℝ) (i : Fin 2) : (AffineMap.lineMap a b t) i=t*(b i-a i)+a i := by
    rw [AffineMap.lineMap_apply];rfl
  constructor
  · rintro ⟨t,eq⟩
    have comp (i : Fin 2) : t*(b i-a i)+a i=c i := by rw [←coord,eq]
    rw [←comp 0,←comp 1];ring
  · intro h
    refine ⟨(c 0-a 0)/(b 0-a 0),?_⟩
    ext i
    fin_cases i
    · change (AffineMap.lineMap a b _) 0=c 0
      rw [coord];field_simp;ring
    · change (AffineMap.lineMap a b _) 1=c 1
      rw [coord];field_simp
      linear_combination -h

private theorem homogeneous_cross (a b w c d t e f z : ℝ) (hw : w≠0) (ht : t≠0) (hz : z≠0) :
    (f/z-b/w)*(c/t-a/w)=(e/z-a/w)*(d/t-b/w) ↔
    a*(d*z-t*f)+b*(t*e-c*z)+w*(c*f-d*e)=0 := by
  have id : ((f/z-b/w)*(c/t-a/w)-(e/z-a/w)*(d/t-b/w))*(w*t*z)=
      a*(d*z-t*f)+b*(t*e-c*z)+w*(c*f-d*e) := by field_simp;ring
  rw [←id,mul_eq_zero,sub_eq_zero]
  simp [hw,ht,hz]

private theorem wx (i : Fin 17) : ((pts i).2.2:ℝ)≠0 := by
  exact_mod_cast (ne_of_gt (affine_distinct.1 i))
private theorem separated : ∀ i j : Fin 17,i≠j → (pts i).1*(pts j).2.2≠(pts j).1*(pts i).2.2 := by decide

/-- Each kernel-checked integer test is exactly incidence on the real affine line. -/
theorem real_line (i j k : Fin 17) (ij : i≠j) : point k∈line[ℝ,point i,point j] ↔ lineContains i j k=true := by
  have ne : point j 0-point i 0≠0 := by
    apply sub_ne_zero.mpr
    change ((pts j).1:ℝ)/(pts j).2.2≠(pts i).1/(pts i).2.2
    intro h
    have h' := (div_eq_div_iff (wx j) (wx i)).mp h
    exact separated j i (Ne.symm ij) (by exact_mod_cast h')
  rw [cross_criterion _ _ _ ne]
  change (((pts k).2.1:ℝ)/(pts k).2.2-(pts i).2.1/(pts i).2.2)*
      ((pts j).1/(pts j).2.2-(pts i).1/(pts i).2.2)=
      ((pts k).1/(pts k).2.2-(pts i).1/(pts i).2.2)*((pts j).2.1/(pts j).2.2-(pts i).2.1/(pts i).2.2) ↔ _
  rw [homogeneous_cross _ _ _ _ _ _ _ _ _ (wx i) (wx j) (wx k)]
  unfold lineContains det
  rw [beq_iff_eq]
  exact_mod_cast Iff.rfl

private theorem cy (i : Fin 5) : (0:Fin 17)≠y i ∧ (1:Fin 17)≠y i := by
  revert i;decide

/-- At most one of the five common neighbors can have disjoint companions across both rows. -/
theorem sharp_columns (S : Finset (Fin 5))
    (hC : ∀ i∈S,∀ j∈S,∀ z : Fin 5,point (c z)∈line[ℝ,point 0,point (y i)] →
      point (c z)∉line[ℝ,point 1,point (y j)])
    (hD : ∀ i∈S,∀ j∈S,∀ z : Fin 5,point (d z)∈line[ℝ,point 0,point (y i)] →
      point (d z)∉line[ℝ,point 1,point (y j)]) : S.card≤1 := by
  apply one_column S
  intro i hi j hj
  constructor
  · intro eq
    exact hC i hi j hj i ((real_line _ _ _ (cy i).1).mpr ((row_pattern i _).1.mpr (Or.inr (Or.inr (Or.inl rfl)))))
      ((real_line _ _ _ (cy j).2).mpr ((row_pattern j _).2.mpr (Or.inr (Or.inr (Or.inl eq)))))
  · intro eq
    exact hD i hi j hj i ((real_line _ _ _ (cy i).1).mpr ((row_pattern i _).1.mpr (Or.inr (Or.inr (Or.inr rfl)))))
      ((real_line _ _ _ (cy j).2).mpr ((row_pattern j _).2.mpr (Or.inr (Or.inr (Or.inr eq)))))

open scoped Classical in
theorem real_no_five (i j : Fin 17) (ij : i≠j) :
    ((Finset.univ : Finset (Fin 17)).filter (fun k=>point k∈line[ℝ,point i,point j])).card≤4 := by
  classical
  simpa only [real_line i j _ ij] using no_five i j ij

def center (t : Fin 2) : Fin 17 := ⟨t.val,by omega⟩
def projection (s : ℤ) (i : Fin 17) := (pts i).2.1-s*(pts i).1
set_option maxHeartbeats 2000000 in
private theorem projection_table : ∀ t : Fin 2,∀ i : Fin 5,∀ a b : Fin 17,a≠b →
    lineContains (center t) (y i) a=true → lineContains (center t) (y i) b=true →
    projection 1 a*(pts b).2.2≠projection 1 b*(pts a).2.2 ∧
    projection (-1) a*(pts b).2.2≠projection (-1) b*(pts a).2.2 := by decide

private theorem projection_real (s : ℤ) (i : Fin 17) :
    point i 1-(s:ℝ)*point i 0=(projection s i:ℝ)/(pts i).2.2 := by
  change ((pts i).2.1:ℝ)/(pts i).2.2-(s:ℝ)*((pts i).1/(pts i).2.2)=_
  unfold projection;push_cast;ring

/-- The selected four-point lines also obey both slope restrictions of the Erdős 101 step. -/
theorem real_projections (t : Fin 2) (i : Fin 5) (a b : Fin 17) (ab : a≠b)
    (am : point a∈line[ℝ,point (center t),point (y i)]) (bm : point b∈line[ℝ,point (center t),point (y i)]) :
    point a 1-(1:ℝ)*point a 0≠point b 1-(1:ℝ)*point b 0 ∧
    point a 1-(-1:ℝ)*point a 0≠point b 1-(-1:ℝ)*point b 0 := by
  have distinct : ∀ t : Fin 2,∀ i : Fin 5,center t≠y i := by decide
  have ne := distinct t i
  have table := projection_table t i a b ab ((real_line _ _ _ ne).mp am) ((real_line _ _ _ ne).mp bm)
  have lift (s : ℤ) (h : projection s a*(pts b).2.2≠projection s b*(pts a).2.2) :
      point a 1-(s:ℝ)*point a 0≠point b 1-(s:ℝ)*point b 0 := by
    rw [projection_real,projection_real]
    intro h'
    have h'' := (div_eq_div_iff (wx a) (wx b)).mp h'
    exact h (by exact_mod_cast h'')
  exact ⟨by simpa using lift 1 table.1,by simpa using lift (-1) table.2⟩

end Erdos101Sharp



theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R1_H2_R3_H2_R3_H3_R1_H2_R1_H4_R1_H3_R1.H1 := by
  classical
  intro V A Y C D E ac ad yc yd info u au v av uv N
  have sub : N⊆Y := Finset.filter_subset _ _
  have ru (i : N) := info u au i (sub i.property) (Finset.mem_filter.mp i.property).2.1
  have rv (i : N) := info v av i (sub i.property) (Finset.mem_filter.mp i.property).2.2
  obtain ⟨c₀,ic₀,hc₀⟩ := row_map V Y C N u sub (Finset.disjoint_left.mp ac au)
    (fun i=>⟨(ru i).1,(ru i).2.2.1,(ru i).2.2.2.1⟩)
  obtain ⟨c₁,ic₁,hc₁⟩ := row_map V Y C N v sub (Finset.disjoint_left.mp ac av)
    (fun i=>⟨(rv i).1,(rv i).2.2.1,(rv i).2.2.2.1⟩)
  obtain ⟨d₀,id₀,hd₀⟩ := row_map V Y D N u sub (Finset.disjoint_left.mp ad au)
    (fun i=>⟨(ru i).1,(ru i).2.2.1,(ru i).2.2.2.2⟩)
  obtain ⟨d₁,id₁,hd₁⟩ := row_map V Y D N v sub (Finset.disjoint_left.mp ad av)
    (fun i=>⟨(rv i).1,(rv i).2.2.1,(rv i).2.2.2.2⟩)
  have sepC := cross_column au av uv sub yc (fun i=>(ru i).1) (fun i=>(rv i).1) (fun i=>(rv i).2.1) hc₀ hc₁
  have sepD := cross_column au av uv sub yd (fun i=>(ru i).1) (fun i=>(rv i).1) (fun i=>(rv i).2.1) hd₀ hd₁
  obtain ⟨S,_,size,good⟩ := pack c₀ c₁ d₀ d₁ ic₀ ic₁ id₀ id₁ sepC sepD Finset.univ
  have h : N.card≤5*S.card := by simpa using size
  refine ⟨S,?_,c₀,c₁,d₀,d₁,⟨ic₀,hc₀⟩,⟨ic₁,hc₁⟩,⟨id₀,hd₀⟩,⟨id₁,hd₁⟩,good⟩
  apply (div_le_iff₀ (by norm_num : (0:ℝ)<5)).mpr
  rw [mul_comm]
  exact_mod_cast h
