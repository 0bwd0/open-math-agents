import OMAReductions.R_Erdos910_erdos_910_parts_i_R3

/-! Continuous real coordinates and cut points in punctiform connected spaces. -/
namespace Erdos910Graphs
open Set Function
open scoped Topology Classical
variable {A : Type*} [TopologicalSpace A] [ConnectedSpace A] {f : A → ℝ}

/-- Clamping the reading of an injective continuous real coordinate is continuous,
even when its inverse on the image is discontinuous. -/
private theorem closed_interval (hf : Continuous f) (inj : Injective f) (l r : A)
    (lr : f l ≤ f r) : IsConnected (f ⁻¹' Icc (f l) (f r)) := by
  let left (x : A) := if f x ≤ f l then l else x
  let right (x : A) := if f r ≤ f x then r else x
  have cl : Continuous left := continuous_if_le hf continuous_const continuous_const.continuousOn
    continuous_id.continuousOn (fun x eq => (inj eq).symm)
  have cr : Continuous right := continuous_if_le continuous_const hf continuous_const.continuousOn
    continuous_id.continuousOn (fun x eq => inj eq)
  have eql (x) : f (left x) = max (f l) (f x) := by
    by_cases h : f x ≤ f l
    · simp [left,h]
    · simp [left,h,max_eq_right (le_of_not_ge h)]
  have eqr (x) : f (right x) = min (f r) (f x) := by
    by_cases h : f r ≤ f x
    · simp [right,h]
    · simp [right,h,min_eq_right (le_of_not_ge h)]
  have eq : range (right ∘ left) = f ⁻¹' Icc (f l) (f r) := by
    ext x
    constructor
    · rintro ⟨y,rfl⟩
      change f l ≤ f (right (left y)) ∧ f (right (left y)) ≤ f r
      rw [eqr,eql]
      exact ⟨le_min lr (le_max_left _ _),min_le_left _ _⟩
    · intro hx
      refine ⟨x,inj ?_⟩
      change f (right (left x)) = f x
      rw [eqr,eql,max_eq_right hx.1,min_eq_right hx.2]
  rw [← eq]
  exact isConnected_range (cr.comp cl)

/-- Pullback of every interval is preconnected. The intervals need not be closed. -/
theorem interval_preconnected (hf : Continuous f) (inj : Injective f)
    (s : Set ℝ) [hs : OrdConnected s] : IsPreconnected (f ⁻¹' s) := by
  intro U V hU hV cover ⟨x,hx,xU⟩ ⟨y,hy,yV⟩
  have one (a b : A) (ab : f a ≤ f b) (ha : f a ∈ s) (hb : f b ∈ s)
      {U V : Set A} (hU : IsOpen U) (hV : IsOpen V) (cov : f ⁻¹' s ⊆ U∪V)
      (aU : a ∈ U) (bV : b ∈ V) : (f ⁻¹' s ∩ (U∩V)).Nonempty := by
    let T := f ⁻¹' Icc (f a) (f b)
    have sub : T ⊆ f ⁻¹' s := fun _ hz => hs.out ha hb hz
    obtain ⟨z,hz,both⟩ := (closed_interval hf inj a b ab).isPreconnected U V hU hV
      (sub.trans cov) ⟨a,⟨le_rfl,ab⟩,aU⟩ ⟨b,⟨ab,le_rfl⟩,bV⟩
    exact ⟨z,sub hz,both⟩
  rcases le_total (f x) (f y) with le|le
  · exact one x y le hx hy hU hV cover xU yV
  · obtain ⟨z,hz,v,u⟩ := one y x le hy hx hV hU (by simpa [union_comm] using cover) yV xU
    exact ⟨z,hz,u,v⟩

private theorem puncture_image {B : Type*} (S : Set B) (p : S) :
    Subtype.val '' ({p}ᶜ : Set S) = S \ {p.val} := by
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact ⟨y.property, fun h => hy (Subtype.ext h)⟩
  · rintro ⟨hx,ne⟩
    exact ⟨⟨x,hx⟩,fun h => ne (congrArg Subtype.val h),rfl⟩

private theorem puncture_preconnected_iff {B : Type*} [TopologicalSpace B] (S : Set B) (p : S) :
    IsPreconnected ({p}ᶜ : Set S) ↔ IsPreconnected (S \ {p.val}) := by
  rw [← puncture_image S p]
  exact Topology.IsInducing.subtypeVal.isPreconnected_image.symm

theorem transport_puncture {B C : Type*} [TopologicalSpace B] [TopologicalSpace C]
    (e : B ≃ₜ C) (p : B) (h : IsPreconnected ({p}ᶜ : Set B)) :
    IsPreconnected ({e p}ᶜ : Set C) := by
  have eq : e '' ({p}ᶜ : Set B) = {e p}ᶜ := by
    rw [image_compl_eq e.bijective,Set.image_singleton]
  rw [← eq]
  exact h.image _ e.continuous.continuousOn

/-- Any connected space admitting a continuous injection into the real line
contains two nondegenerate connected subsets of different homeomorphism types. -/
theorem different_types (hf : Continuous f) (inj : Injective f) (l r : A) (lr : f l < f r) :
    ∃ C O : Set A, IsConnected C ∧ C.Nontrivial ∧ IsConnected O ∧ O.Nontrivial ∧
      ¬ Nonempty (C ≃ₜ O) := by
  let C := f ⁻¹' Icc (f l) (f r)
  let O := f ⁻¹' Ioo (f l) (f r)
  have full : Icc (f l) (f r) ⊆ range f :=
    (isConnected_range hf).isPreconnected.ordConnected.out ⟨l,rfl⟩ ⟨r,rfl⟩
  have between (a b : ℝ) (al : f l ≤ a) (ab : a < b) (br : b ≤ f r) :
      ∃ x : A, a < f x ∧ f x < b := by
    obtain ⟨s,as,sb⟩ := exists_between ab
    obtain ⟨x,hx⟩ := full ⟨al.trans as.le,sb.le.trans br⟩
    exact ⟨x,hx ▸ as,hx ▸ sb⟩
  obtain ⟨m,lm,mr⟩ := between _ _ le_rfl lr le_rfl
  obtain ⟨n,mn,nr⟩ := between _ _ lm.le mr le_rfl
  have noncut : IsPreconnected (C \ {l}) := by
    have eq : C \ {l} = f ⁻¹' Ioc (f l) (f r) := by
      ext x
      change (f l ≤ f x ∧ f x ≤ f r) ∧ x ≠ l ↔ f l < f x ∧ f x ≤ f r
      constructor
      · rintro ⟨⟨h,k⟩,ne⟩; exact ⟨lt_of_le_of_ne h (fun eq => ne (inj eq.symm)),k⟩
      · rintro ⟨h,k⟩; exact ⟨⟨h.le,k⟩,fun eq => h.ne (congrArg f eq.symm)⟩
    rw [eq]
    exact interval_preconnected hf inj _
  have cut (p : O) : ¬ IsPreconnected (O \ {p.val}) := by
    intro h
    obtain ⟨a,la,ap⟩ := between _ _ le_rfl p.property.1 p.property.2.le
    obtain ⟨b,pb,br⟩ := between _ _ p.property.1.le p.property.2 le_rfl
    have cov : O \ {p.val} ⊆ (f ⁻¹' Iio (f p)) ∪ (f ⁻¹' Ioi (f p)) := by
      intro x hx
      exact lt_or_gt_of_ne fun eq => hx.2 (inj eq)
    have ain : a ∈ O \ {p.val} := ⟨⟨la,ap.trans p.property.2⟩,fun eq => ap.ne (congrArg f eq)⟩
    have bin : b ∈ O \ {p.val} := ⟨⟨p.property.1.trans pb,br⟩,fun eq => pb.ne (congrArg f eq.symm)⟩
    obtain ⟨z,_,zl,zr⟩ := h _ _ (isOpen_Iio.preimage hf) (isOpen_Ioi.preimage hf) cov
      ⟨a,ain,ap⟩ ⟨b,bin,pb⟩
    change f z < f p at zl
    change f p < f z at zr
    exact (lt_asymm zl zr)
  refine ⟨C,O,closed_interval hf inj l r lr.le,⟨l,⟨le_rfl,lr.le⟩,r,⟨lr.le,le_rfl⟩,fun eq => lr.ne (congrArg f eq)⟩,
    ⟨⟨m,lm,mr⟩,interval_preconnected hf inj _⟩,
    ⟨m,⟨lm,mr⟩,n,⟨lm.trans mn,nr⟩,fun eq => mn.ne (congrArg f eq)⟩,?_⟩
  rintro ⟨e⟩
  let p : C := ⟨l,le_rfl,lr.le⟩
  exact cut (e p) ((puncture_preconnected_iff O _).mp
    (transport_puncture e p ((puncture_preconnected_iff C p).mpr noncut)))
end Erdos910Graphs
namespace Erdos910Graphs
open Set Function
open scoped Topology Classical
/-- Removing a non-cut point cannot introduce a new non-cut point. If there
were a homeomorphism onto the punctured space, it would inject the finite
set of non-cut points into itself while omitting the point removed. -/
theorem finite_noncut {A : Type*} [TopologicalSpace A] [T1Space A] [ConnectedSpace A] [Nontrivial A]
    (p : A) (hp : IsPreconnected ({p}ᶜ : Set A))
    (finite : ({q : A | IsPreconnected ({q}ᶜ : Set A)} : Set A).Finite) :
    ∃ S : Set A, IsConnected S ∧ S.Nontrivial ∧ ¬ Nonempty (S ≃ₜ A) := by
  classical
  let : Infinite A := PreconnectedSpace.infinite
  let D : Set A := {p}ᶜ
  have big : D.Infinite := (Set.finite_singleton p).infinite_compl
  refine ⟨D,⟨big.nonempty,hp⟩,big.nontrivial,?_⟩
  rintro ⟨e⟩
  let N := {q : A | IsPreconnected ({q}ᶜ : Set A)}
  let : Finite N := finite.to_subtype
  have preserves (q : N) : ((e.symm q.val).val) ∈ N := by
    let z := e.symm q.val
    have h := (puncture_preconnected_iff D z).mp (transport_puncture e.symm q.val q.property)
    have dense : Dense (D \ {z.val}) := (dense_compl_singleton p).inter_of_isOpen_right
      (dense_compl_singleton z.val) isClosed_singleton.isOpen_compl
    apply h.subset_closure (fun _ hx => hx.2)
    rw [dense.closure_eq]; exact subset_univ _
  let shift (q : N) : N := ⟨(e.symm q.val).val,preserves q⟩
  have injective : Injective shift := by
    intro x y eq
    have vals : (e.symm x.val).val = (e.symm y.val).val := congrArg (fun q : N => q.val) eq
    exact Subtype.ext (e.symm.injective (Subtype.ext vals))
  obtain ⟨q,hq⟩ := Finite.surjective_of_injective injective (⟨p,hp⟩ : N)
  exact (e.symm q.val).property (congrArg Subtype.val hq)

/-- Put a witness found inside a subtype back into its ambient space. -/
theorem ambient {A : Type*} [TopologicalSpace A] {X : Set A} {S : Set X}
    (hc : IsConnected S) (hnt : S.Nontrivial) (different : ¬ Nonempty (S ≃ₜ X)) :
    ∃ Y ⊆ X, IsConnected Y ∧ Y.Nontrivial ∧ ¬ Nonempty (Y ≃ₜ X) := by
  refine ⟨Subtype.val '' S,fun _ ⟨x,_,hx⟩ => hx ▸ x.property,
    hc.image _ continuous_subtype_val.continuousOn,?_,?_⟩
  · obtain ⟨a,ha,b,hb,ne⟩ := hnt
    exact ⟨a.val,⟨a,ha,rfl⟩,b.val,⟨b,hb,rfl⟩,fun eq => ne (Subtype.ext eq)⟩
  · rintro ⟨e⟩
    exact different ⟨(Topology.IsEmbedding.subtypeVal.homeomorphImage S).trans e⟩

theorem graph_witness {A : Type*} [TopologicalSpace A] {X : Set A}
    (hc : IsConnected X) (hnt : X.Nontrivial) (f : X → ℝ) (hf : Continuous f) (inj : Injective f) :
    ∃ Y ⊆ X, IsConnected Y ∧ Y.Nontrivial ∧ ¬ Nonempty (Y ≃ₜ X) := by
  let : ConnectedSpace X := isConnected_iff_connectedSpace.mp hc
  obtain ⟨a,ha,b,hb,ne⟩ := hnt
  let x : X := ⟨a,ha⟩
  let y : X := ⟨b,hb⟩
  have diff : f x ≠ f y := fun eq => ne (congrArg Subtype.val (inj eq))
  have pair : ∃ l r : X, f l < f r := (lt_or_gt_of_ne diff).elim (fun h => ⟨x,y,h⟩) (fun h => ⟨y,x,h⟩)
  obtain ⟨l,r,lr⟩ := pair
  obtain ⟨C,O,c,cn,o,ont,notHomeo⟩ := different_types hf inj l r lr
  by_cases a : Nonempty (C ≃ₜ X)
  · obtain ⟨g⟩ := a
    exact ambient o ont (fun ⟨e⟩ => notHomeo ⟨g.trans e.symm⟩)
  · exact ambient c cn a
end Erdos910Graphs
namespace OMA.R_Erdos910_erdos_910_parts_i_R3_H2_R1
open Set Function
open scoped Classical

/-- Every nondegenerate connected subspace has only cut points. -/
def H1 : Prop :=
  ∀ (n : ℕ) (X : Set (EuclideanSpace ℝ (Fin n))), IsConnected X → X.Nontrivial →
    (∀ K ⊆ X, IsCompact K → IsConnected K → K.Subsingleton) →
    (∀ Z ⊆ X, IsConnected Z → Z.Nontrivial → ∀ f : Z → ℝ, Continuous f → ¬ Injective f) →
    (∀ Z ⊆ X, IsConnected Z → Z.Nontrivial → ∀ p : Z, ¬ IsPreconnected ({p}ᶜ : Set Z)) →
    ∃ Y ⊆ X, IsConnected Y ∧ Y.Nontrivial ∧ ¬ Nonempty (Y ≃ₜ X)

/-- Every nondegenerate connected subspace has infinitely many non-cut points. -/
def H2 : Prop :=
  ∀ (n : ℕ) (X : Set (EuclideanSpace ℝ (Fin n))), IsConnected X → X.Nontrivial →
    (∀ K ⊆ X, IsCompact K → IsConnected K → K.Subsingleton) →
    (∀ Z ⊆ X, IsConnected Z → Z.Nontrivial → ∀ f : Z → ℝ, Continuous f → ¬ Injective f) →
    (∀ Z ⊆ X, IsConnected Z → Z.Nontrivial →
      ({p : Z | IsPreconnected ({p}ᶜ : Set Z)} : Set Z).Infinite) →
    ∃ Y ⊆ X, IsConnected Y ∧ Y.Nontrivial ∧ ¬ Nonempty (Y ≃ₜ X)

theorem main : H1 → H2 → OMA.R_Erdos910_erdos_910_parts_i_R3.H2 := by
  classical
  intro allCut infiniteCase n X hc hn punctiform
  by_contra failed
  have same (Z) (sub : Z ⊆ X) (hZ : IsConnected Z) (hzn : Z.Nontrivial) : Nonempty (Z ≃ₜ X) :=
    Classical.byContradiction (fun ne => failed ⟨Z,sub,hZ,hzn,ne⟩)
  have nonlinear (Z) (sub : Z ⊆ X) (hZ : IsConnected Z) (hzn : Z.Nontrivial)
      (f : Z → ℝ) (cf : Continuous f) (inj : Injective f) : False := by
    obtain ⟨e⟩ := same Z sub hZ hzn
    exact failed (Erdos910Graphs.graph_witness hc hn (f ∘ e.symm) (cf.comp e.symm.continuous) (inj.comp e.symm.injective))
  let N := {p : X | IsPreconnected ({p}ᶜ : Set X)}
  by_cases finite : N.Finite
  · by_cases ex : N.Nonempty
    · obtain ⟨p,hp⟩ := ex
      let : Nontrivial X := Set.nontrivial_coe_sort.mpr hn
      let : ConnectedSpace X := isConnected_iff_connectedSpace.mp hc
      obtain ⟨S,c,nt,diff⟩ := Erdos910Graphs.finite_noncut p hp finite
      exact failed (Erdos910Graphs.ambient c nt diff)
    · apply failed (allCut n X hc hn punctiform nonlinear ?_)
      intro Z sub c nt p hp
      obtain ⟨e⟩ := same Z sub c nt
      exact ex ⟨e p,Erdos910Graphs.transport_puncture e p hp⟩
  · apply failed (infiniteCase n X hc hn punctiform nonlinear ?_)
    intro Z sub c nt hfinite
    obtain ⟨e⟩ := same Z sub c nt
    apply finite
    apply (hfinite.image e).subset
    intro p hp
    exact ⟨e.symm p,Erdos910Graphs.transport_puncture e.symm p hp,e.apply_symm_apply p⟩
end OMA.R_Erdos910_erdos_910_parts_i_R3_H2_R1
