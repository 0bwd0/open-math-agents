import OMAStatements.S_mo_293326
import Mathlib.Algebra.Module.CharacterModule
import Mathlib.RingTheory.Noetherian.Basic

open CategoryTheory
open OMA.S_mo_293326

private structure Disc (A : Type*) where
  of ::
  val : A

namespace Disc

instance {A : Type*} [Zero A] : Zero (Disc A) := ⟨⟨0⟩⟩
instance {A : Type*} [Add A] : Add (Disc A) := ⟨fun x y => ⟨x.val + y.val⟩⟩
instance {A : Type*} [Neg A] : Neg (Disc A) := ⟨fun x => ⟨-x.val⟩⟩
instance {A : Type*} [Sub A] : Sub (Disc A) := ⟨fun x y => ⟨x.val - y.val⟩⟩
instance {A : Type*} [SMul ℕ A] : SMul ℕ (Disc A) := ⟨fun n x => ⟨n • x.val⟩⟩
instance {A : Type*} [SMul ℤ A] : SMul ℤ (Disc A) := ⟨fun n x => ⟨n • x.val⟩⟩

instance {A : Type*} [AddCommGroup A] : AddCommGroup (Disc A) :=
  Function.Injective.addCommGroup Disc.val (fun x y h => by cases x; cases y; cases h; rfl)
    rfl (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

instance {A : Type*} : TopologicalSpace (Disc A) := ⊥
instance {A : Type*} : DiscreteTopology (Disc A) := ⟨rfl⟩
instance {A : Type*} [AddCommGroup A] : IsTopologicalAddGroup (Disc A) where
  continuous_add := continuous_of_discreteTopology
  continuous_neg := continuous_of_discreteTopology
instance {A : Type*} [AddCommGroup A] : ContinuousSMul ℤ (Disc A) where
  continuous_smul := continuous_of_discreteTopology

end Disc

private lemma discrete_continuousMap {G X : Type*} [TopologicalSpace G] [CompactSpace G]
    [TopologicalSpace X] [DiscreteTopology X] : DiscreteTopology C(G, X) := by
  rw [discreteTopology_iff_isOpen_singleton]
  intro f
  have hfin : (Set.range f).Finite := (isCompact_range f.continuous).finite_of_discrete
  let s := hfin.toFinset
  have heq : ({f} : Set C(G, X)) = ⋂ x ∈ s, {g : C(G, X) | Set.MapsTo g (f ⁻¹' {x}) {x}} := by
    ext g
    simp only [Set.mem_singleton_iff, Set.mem_iInter, Set.mem_ofPred_eq, s, Set.Finite.mem_toFinset]
    constructor
    · rintro rfl x _ t ht
      exact ht
    · intro hg
      ext t
      have hmem : f t ∈ Set.range f := ⟨t, rfl⟩
      exact hg (f t) hmem rfl
  rw [heq]
  refine isOpen_biInter_finset fun x _ => ?_
  exact ContinuousMap.isOpen_setOfPred_mapsTo (isClosed_singleton.preimage f.continuous).isCompact
    (isOpen_discrete {x})

private lemma torsion_continuousMap {G X : Type*} [TopologicalSpace G] [CompactSpace G]
    [TopologicalSpace X] [DiscreteTopology X] [AddCommGroup X] (hX : IsAddTorsion X) :
    IsAddTorsion C(G, X) := by
  intro f
  have hfin : (Set.range f).Finite := (isCompact_range f.continuous).finite_of_discrete
  let s := hfin.toFinset
  let N : ℕ := ∏ x ∈ s, addOrderOf x
  have hN_pos : 0 < N := Finset.prod_pos fun x _ => addOrderOf_pos_iff.mpr (hX x)
  refine isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨N, hN_pos, ?_⟩
  ext g
  change N • f g = 0
  have hmem : f g ∈ s := hfin.mem_toFinset.mpr ⟨g, rfl⟩
  have hdvd : addOrderOf (f g) ∣ N := Finset.dvd_prod_of_mem _ hmem
  obtain ⟨m, hm⟩ := hdvd
  rw [hm, mul_nsmul, addOrderOf_nsmul_eq_zero, nsmul_zero]

private lemma torsion_resolutionX {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] (M : TopRep ℤ G) [DiscreteTopology M]
    (hM : IsAddTorsion M) (i : ℕ) :
    IsAddTorsion (M.resolutionX i) ∧ DiscreteTopology (M.resolutionX i) := by
  induction i with
  | zero => exact ⟨hM, inferInstance⟩
  | succ i ih =>
    obtain ⟨htor, hdisc⟩ := ih
    have : DiscreteTopology (M.resolutionX i) := hdisc
    refine ⟨torsion_continuousMap htor, discrete_continuousMap⟩

private lemma torsion_continuousCohomology {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] (M : TopRep ℤ G) [DiscreteTopology M]
    (hM : IsAddTorsion M) (i : ℕ) :
    IsAddTorsion (continuousCohomology i M) := by
  have htorX : IsAddTorsion (M.resolutionX (i + 1)) := (torsion_resolutionX M hM (i + 1)).1
  have htorInv : IsAddTorsion (M.homogeneousCochains.X i) := fun v => by
    obtain ⟨n, hn, hnv⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp (htorX v.1)
    exact isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨n, hn, Subtype.ext hnv⟩
  let S := M.homogeneousCochains.sc i
  let F := forget₂ (TopModuleCat ℤ) (ModuleCat ℤ)
  have hsurj : Function.Surjective ((S.map F).homologyπ).hom :=
    (ModuleCat.epi_iff_surjective _).mp inferInstance
  have hinj : Function.Injective ((S.map F).iCycles).hom :=
    (ModuleCat.mono_iff_injective _).mp inferInstance
  let iso : (S.map F).homology ≅ F.obj (continuousCohomology i M) :=
    S.mapHomologyIso F
  intro x
  obtain ⟨y, hy⟩ := hsurj (iso.inv.hom x)
  have hy_tor : IsOfFinAddOrder ((S.map F).iCycles.hom y) := htorInv _
  obtain ⟨n, hn, hny⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp hy_tor
  refine isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨n, hn, ?_⟩
  have hy0 : n • y = 0 := hinj (by rw [map_nsmul, hny, map_zero])
  have hx0 : n • iso.inv.hom x = 0 := by rw [← hy, ← map_nsmul, hy0, map_zero]
  have hx1 : iso.inv.hom (n • x) = 0 := by rwa [map_nsmul]
  exact (ConcreteCategory.bijective_of_isIso iso.inv).1 (by rw [hx1, map_zero])

private noncomputable def torsionSubgroup (D : Type*) [AddCommGroup D] : AddSubgroup D where
  carrier := {x | IsOfFinAddOrder x}
  zero_mem' := isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨1, one_pos, nsmul_zero 1⟩
  add_mem' hx hy := hx.add hy
  neg_mem' hx := hx.neg

private lemma torsion_embeds_torsionDivisible (A : Type*) [AddCommGroup A] (hA : IsAddTorsion A) :
    IsSubgroupOf TorsionDivisible A := by
  let D := CharacterModule A → AddCircle (1 : ℚ)
  let B := torsionSubgroup D
  refine ⟨↥B, inferInstance, ⟨?_, ?_⟩, ?_⟩
  · intro b
    obtain ⟨n, hn, hnb⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp b.2
    exact isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨n, hn, Subtype.ext hnb⟩
  · intro n hn ⟨f, hf⟩
    obtain ⟨m, hm_pos, hmf⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp hf
    let g : D := fun c => DivisibleBy.div (f c) (n : ℤ)
    have hgn : n • g = f := by
      ext c
      change n • DivisibleBy.div (f c) (n : ℤ) = f c
      have hz : (n : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hn
      rw [← natCast_zsmul]
      exact DivisibleBy.div_cancel (f c) hz
    have hg_tor : IsOfFinAddOrder g := by
      refine isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨m * n, Nat.mul_pos hm_pos (Nat.pos_of_ne_zero hn), ?_⟩
      rw [mul_comm m n, mul_nsmul, hgn, hmf]
    refine ⟨⟨g, hg_tor⟩, Subtype.ext hgn⟩
  · have hmem : ∀ a : A, IsOfFinAddOrder (fun c : CharacterModule A => c a) := by
      intro a
      obtain ⟨n, hn, hna⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp (hA a)
      refine isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨n, hn, ?_⟩
      ext c
      change n • c a = 0
      rw [← map_nsmul, hna, map_zero]
    refine ⟨{
      toFun := fun a => ⟨fun c => c a, hmem a⟩
      map_zero' := Subtype.ext (funext fun c => map_zero c)
      map_add' := fun a₁ a₂ => Subtype.ext (funext fun c => map_add c a₁ a₂)
    }, ?_⟩
    intro a₁ a₂ h
    rw [← sub_eq_zero]
    apply CharacterModule.eq_zero_of_character_apply
    intro c
    have h' : c a₁ = c a₂ := congrFun (congrArg Subtype.val h) c
    rw [map_sub, h', sub_self]

private lemma isSubquotientOf_of_isSubgroupOf (P : GroupProperty) (A : Type*)
    [AddCommGroup A] (h : IsSubgroupOf P A) : IsSubquotientOf P A := by
  obtain ⟨B, hB, hPB, f, hf⟩ := h
  have hbij : Function.Bijective f.rangeRestrict :=
    ⟨fun _ _ h => hf (congrArg Subtype.val h), fun ⟨_, a, rfl⟩ => ⟨a, rfl⟩⟩
  let e := AddEquiv.ofBijective f.rangeRestrict hbij
  exact ⟨B, hB, hPB, f.range, e.symm.toAddMonoidHom, e.symm.surjective⟩

private lemma trivial_d_zero_one {G V : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [AddCommGroup V] [TopologicalSpace V] [IsTopologicalAddGroup V]
    [ContinuousSMul ℤ V] :
    (TopRep.of (ContRepresentation.trivial ℤ G V)).homogeneousCochains.d 0 1 = 0 := by
  let M := TopRep.of (ContRepresentation.trivial ℤ G V)
  ext f
  simp only [TopModuleCat.hom_zero, zero_apply]
  have hhom : ((M.homogeneousCochains.d 0 1).hom f).1 = (TopRep.d M 1).hom f.1 :=
    TopRep.homogeneousCochains.d_apply M 0 f
  apply Subtype.ext
  rw [hhom]
  ext x y
  change (f.1 y - f.1 x : V) = 0
  have hinv := (ContRepresentation.mem_invariants f.1).mp f.2 (x * y⁻¹)
  have hval : ((M.resolutionX 1).ρ (x * y⁻¹) f.1) x = f.1 x := congrArg (fun u : C(G, V) => u x) hinv
  change f.1 ((x * y⁻¹)⁻¹ * x) = f.1 x at hval
  have harg : (x * y⁻¹)⁻¹ * x = y := by group
  rw [harg] at hval
  rw [hval, sub_self]

private lemma trivial_cocycle_of_d_eq_zero {G V : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [AddCommGroup V] [TopologicalSpace V] [IsTopologicalAddGroup V]
    [ContinuousSMul ℤ V] (φ : (TopRep.of (ContRepresentation.trivial ℤ G V)).homogeneousCochains.X 1) :
    ((TopRep.of (ContRepresentation.trivial ℤ G V)).homogeneousCochains.d 1 2).hom φ = 0 ↔
      ∀ x y z : G, φ.1 y z - (φ.1 x z - φ.1 x y) = 0 := by
  let M := TopRep.of (ContRepresentation.trivial ℤ G V)
  constructor
  · intro h x y z
    have h1 : ((M.homogeneousCochains.d 1 2).hom φ).1 = 0 := congrArg Subtype.val h
    rw [TopRep.homogeneousCochains.d_apply M 1 φ] at h1
    exact congrFun (congrFun (congrFun
      (congrArg (fun u : C(G, C(G, C(G, V))) => fun a b c => u a b c) h1) x) y) z
  · intro h
    apply Subtype.ext
    rw [TopRep.homogeneousCochains.d_apply M 1 φ]
    ext x y z
    exact h x y z

private lemma trivial_homology_one_two_smul {G V : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [AddCommGroup V] [TopologicalSpace V] [IsTopologicalAddGroup V]
    [ContinuousSMul ℤ V]
    (h2 : ∀ φ : (TopRep.of (ContRepresentation.trivial ℤ G V)).homogeneousCochains.X 1,
      ((TopRep.of (ContRepresentation.trivial ℤ G V)).homogeneousCochains.d 1 2).hom φ = 0 →
      (2 : ℕ) • φ = 0) :
    ∀ c : continuousCohomology 1 (TopRep.of (ContRepresentation.trivial ℤ G V)),
      (2 : ℕ) • c = 0 := by
  let M := TopRep.of (ContRepresentation.trivial ℤ G V)
  let S := M.homogeneousCochains.sc 1
  let F := forget₂ (TopModuleCat ℤ) (ModuleCat ℤ)
  have hsurj : Function.Surjective ((S.map F).homologyπ).hom :=
    (ModuleCat.epi_iff_surjective _).mp inferInstance
  let iso : (S.map F).homology ≅ F.obj (continuousCohomology 1 M) :=
    S.mapHomologyIso F
  intro c
  obtain ⟨y, hy⟩ := hsurj (iso.inv.hom c)
  have hy_coc : (M.homogeneousCochains.d 1 2).hom ((S.map F).iCycles.hom y) = 0 := by
    have hcomp := ConcreteCategory.congr_hom ((S.map F).iCycles_g) y
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_zero,
      LinearMap.zero_apply] at hcomp
    have hnext : (ComplexShape.up ℕ).next 1 = 2 := by simp
    have hg : ∀ b : ℕ, b = 2 → ∀ x : M.homogeneousCochains.X 1,
        (M.homogeneousCochains.d 1 b).hom x = 0 → (M.homogeneousCochains.d 1 2).hom x = 0 := by
      rintro b rfl x hx; exact hx
    exact hg _ hnext _ hcomp
  have hy2 : (2 : ℕ) • ((S.map F).iCycles.hom y) = 0 := h2 _ hy_coc
  have hinj : Function.Injective ((S.map F).iCycles).hom :=
    (ModuleCat.mono_iff_injective _).mp inferInstance
  have hy0 : (2 : ℕ) • y = 0 := hinj (by rw [map_nsmul, hy2, map_zero])
  have hc0 : (2 : ℕ) • iso.inv.hom c = 0 := by rw [← hy, ← map_nsmul, hy0, map_zero]
  have hc1 : iso.inv.hom ((2 : ℕ) • c) = 0 := by rwa [map_nsmul]
  exact (ConcreteCategory.bijective_of_isIso iso.inv).1 (by rw [hc1, map_zero])

private lemma trivial_homology_one_embed {G V ι : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [AddCommGroup V] [TopologicalSpace V] [IsTopologicalAddGroup V]
    [ContinuousSMul ℤ V]
    (f : ι → (TopRep.of (ContRepresentation.trivial ℤ G V)).homogeneousCochains.X 1)
    (hf : ∀ i, ((TopRep.of (ContRepresentation.trivial ℤ G V)).homogeneousCochains.d 1 2).hom (f i) = 0) :
    ∃ g : ι → continuousCohomology 1 (TopRep.of (ContRepresentation.trivial ℤ G V)),
      (∀ i, f i = 0 → g i = 0) ∧
      (∀ i j, g i = g j → f i = f j) := by
  let M := TopRep.of (ContRepresentation.trivial ℤ G V)
  let S := M.homogeneousCochains.sc 1
  let F := forget₂ (TopModuleCat ℤ) (ModuleCat ℤ)
  have hSf : S.f = 0 := by
    change M.homogeneousCochains.d ((ComplexShape.up ℕ).prev 1) 1 = 0
    have hprev : (ComplexShape.up ℕ).prev 1 = 0 := by simp
    have h01 : ∀ a : ℕ, a = 0 → M.homogeneousCochains.d a 1 = 0 := by
      rintro a rfl; exact trivial_d_zero_one
    exact h01 _ hprev
  have hf0 : (S.map F).f = 0 := by
    change F.map S.f = 0
    rw [hSf, Functor.map_zero]
  haveI : IsIso (S.map F).homologyπ := ShortComplex.isIso_homologyπ (S.map F) hf0
  let iso : (S.map F).homology ≅ F.obj (continuousCohomology 1 M) :=
    S.mapHomologyIso F
  let k (i : ι) : ModuleCat.of ℤ ℤ ⟶ (S.map F).X₂ :=
    ModuleCat.ofHom (LinearMap.toSpanSingleton ℤ ((S.map F).X₂) (f i))
  have hk (i : ι) : k i ≫ (S.map F).g = 0 := by
    apply ModuleCat.hom_ext
    ext
    change (S.map F).g.hom ((k i).hom 1) = 0
    have hk1 : (k i).hom 1 = f i := LinearMap.toSpanSingleton_apply_one ℤ ((S.map F).X₂) (f i)
    rw [hk1]
    have hnext : (ComplexShape.up ℕ).next 1 = 2 := by simp
    have hg : ∀ b : ℕ, b = 2 → ∀ x : M.homogeneousCochains.X 1,
        (M.homogeneousCochains.d 1 2).hom x = 0 → (M.homogeneousCochains.d 1 b).hom x = 0 := by
      rintro b rfl x hx; exact hx
    exact hg _ hnext _ (hf i)
  let cyc (i : ι) : (S.map F).cycles := ((S.map F).liftCycles (k i) (hk i)).hom (1 : ℤ)
  have hcyc (i : ι) : (S.map F).iCycles.hom (cyc i) = f i := by
    have h1 := ConcreteCategory.congr_hom ((S.map F).liftCycles_i (k i) (hk i)) (1 : ℤ)
    change (S.map F).iCycles.hom (cyc i) = (k i).hom 1 at h1
    exact h1.trans (LinearMap.toSpanSingleton_apply_one ℤ ((S.map F).X₂) (f i))
  let g (i : ι) : continuousCohomology 1 M := iso.hom.hom ((S.map F).homologyπ.hom (cyc i))
  refine ⟨g, ?_, ?_⟩
  · intro i hi0
    have hci : cyc i = 0 :=
      (ModuleCat.mono_iff_injective (S.map F).iCycles).mp inferInstance
        (by rw [hcyc i, hi0, map_zero]; rfl)
    dsimp [g]
    rw [hci, map_zero, map_zero]
  · intro i j hij
    have h1 : (S.map F).homologyπ.hom (cyc i) = (S.map F).homologyπ.hom (cyc j) :=
      (ConcreteCategory.bijective_of_isIso iso.hom).1 hij
    have h2 : cyc i = cyc j :=
      (ConcreteCategory.bijective_of_isIso (S.map F).homologyπ).1 h1
    rw [← hcyc i, ← hcyc j, h2]

private structure G2 where
  of ::
  val : ZMod 2
  deriving DecidableEq

namespace G2

instance : Group G2 where
  mul x y := ⟨x.val + y.val⟩
  one := ⟨0⟩
  inv x := ⟨x.val⟩
  mul_assoc x y z := congrArg G2.of (add_assoc x.val y.val z.val)
  one_mul x := congrArg G2.of (zero_add x.val)
  mul_one x := congrArg G2.of (add_zero x.val)
  inv_mul_cancel x := by
    rcases x with ⟨x⟩
    have h : x + x = 0 := by fin_cases x <;> decide
    exact congrArg G2.of h

instance : TopologicalSpace G2 := ⊥
instance : DiscreteTopology G2 := ⟨rfl⟩
instance : CompactSpace G2 := by
  haveI : Finite G2 := Finite.of_injective G2.val fun x y h => by
    cases x; cases y; cases h; rfl
  exact Finite.compactSpace
instance : T2Space G2 := inferInstance
instance : TotallyDisconnectedSpace G2 := inferInstance
instance : IsTopologicalGroup G2 where
  continuous_mul := continuous_of_discreteTopology
  continuous_inv := continuous_of_discreteTopology

end G2

private lemma not_holds_torsion_torsion :
    ¬ HoldsInCohomology.{0} TorsionDivisible TorsionDivisible := by
  intro hholds
  let M := TopRep.of (ContRepresentation.trivial ℤ G2 (Disc (AddCircle (1 : ℚ))))
  have hcont : Continuous (fun p : G2 × M ↦ M.ρ p.1 p.2) := continuous_snd
  have hM : TorsionDivisible M := by
    refine ⟨?_, ?_⟩
    · intro ⟨x⟩
      induction x using QuotientAddGroup.induction_on with
      | H q =>
        refine isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨q.den, q.pos, ?_⟩
        apply congrArg Disc.of
        change (q.den : ℕ) • (QuotientAddGroup.mk q : AddCircle (1 : ℚ)) = 0
        rw [← QuotientAddGroup.mk_nsmul, AddCircle.coe_eq_zero_iff]
        refine ⟨q.num, ?_⟩
        rw [zsmul_one, nsmul_eq_mul, mul_comm, Rat.mul_den_eq_num]
    · intro n hn ⟨y⟩
      have hz : (n : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hn
      refine ⟨⟨DivisibleBy.div y (n : ℤ)⟩, ?_⟩
      apply congrArg Disc.of
      change n • DivisibleBy.div y (n : ℤ) = y
      rw [← natCast_zsmul]
      exact DivisibleBy.div_cancel y hz
  have hcoh := hholds G2 M hcont hM 1
  have htwo_coc : ∀ φ : M.homogeneousCochains.X 1,
      (M.homogeneousCochains.d 1 2).hom φ = 0 → (2 : ℕ) • φ = 0 := by
    intro φ hφ
    apply Subtype.ext
    ext x y
    have hcoc := (trivial_cocycle_of_d_eq_zero φ).mp hφ
    have hyx : φ.1 y x = - φ.1 x y := by
      have hx0 : φ.1 x x = 0 := by simpa [sub_self] using hcoc x x x
      have h2 := hcoc x y x
      rw [hx0, zero_sub, sub_neg_eq_add] at h2
      exact eq_neg_of_add_eq_zero_left h2
    have hinv := (ContRepresentation.mem_invariants φ.1).mp φ.2 (x * y⁻¹)
    have hval := congrFun (congrFun (congrArg (fun u : C(G2, C(G2, Disc (AddCircle (1 : ℚ)))) =>
      fun a b => u a b) hinv) x) y
    change φ.1 ((x * y⁻¹)⁻¹ * x) ((x * y⁻¹)⁻¹ * y) = φ.1 x y at hval
    have ha1 : (x * y⁻¹)⁻¹ * x = y := by group
    have ha2 : (x * y⁻¹)⁻¹ * y = x := by
      rcases x with ⟨x⟩; rcases y with ⟨y⟩
      fin_cases x <;> fin_cases y <;> rfl
    rw [ha1, ha2, hyx] at hval
    have hsum : φ.1 x y + φ.1 x y = 0 := by
      nth_rw 1 [← hval]
      exact neg_add_cancel _
    change (2 : ℕ) • φ.1 x y = 0
    rw [two_nsmul]
    exact hsum
  have htwo_coh : ∀ c : continuousCohomology 1 M, (2 : ℕ) • c = 0 :=
    trivial_homology_one_two_smul htwo_coc
  let φ0_fun : G2 → C(G2, Disc (AddCircle (1 : ℚ))) := fun x =>
    ⟨fun y => if x = y then 0 else Disc.of (QuotientAddGroup.mk (1 / 2 : ℚ)), continuous_of_discreteTopology⟩
  let φ0_c : C(G2, C(G2, Disc (AddCircle (1 : ℚ)))) :=
    ⟨φ0_fun, continuous_of_discreteTopology⟩
  have hφ0_inv : φ0_c ∈ (M.resolutionX 2).ρ.invariants := by
    rw [ContRepresentation.mem_invariants]
    intro g
    ext x y
    change (if g⁻¹ * x = g⁻¹ * y then 0 else Disc.of (QuotientAddGroup.mk (1 / 2 : ℚ))) =
      if x = y then 0 else Disc.of (QuotientAddGroup.mk (1 / 2 : ℚ))
    simp [mul_left_cancel_iff]
  let φ0 : M.homogeneousCochains.X 1 := ⟨φ0_c, hφ0_inv⟩
  have hφ0_coc : (M.homogeneousCochains.d 1 2).hom φ0 = 0 := by
    rw [trivial_cocycle_of_d_eq_zero]
    intro x y z
    change (if y = z then (0 : Disc (AddCircle (1 : ℚ))) else Disc.of (QuotientAddGroup.mk (1 / 2 : ℚ))) -
        ((if x = z then 0 else Disc.of (QuotientAddGroup.mk (1 / 2 : ℚ))) -
        (if x = y then 0 else Disc.of (QuotientAddGroup.mk (1 / 2 : ℚ)))) = 0
    have hhalf : Disc.of (QuotientAddGroup.mk (2⁻¹ : ℚ)) +
        Disc.of (QuotientAddGroup.mk (2⁻¹ : ℚ)) = (0 : Disc (AddCircle (1 : ℚ))) := by
      apply congrArg Disc.of
      change (QuotientAddGroup.mk (2⁻¹ : ℚ) : AddCircle (1 : ℚ)) + QuotientAddGroup.mk (2⁻¹ : ℚ) = 0
      rw [← QuotientAddGroup.mk_add, AddCircle.coe_eq_zero_iff]
      exact ⟨1, by norm_num⟩
    have h2card : ∀ a b c : G2, a ≠ b → b ≠ c → a ≠ c → False := by
      rintro ⟨a⟩ ⟨b⟩ ⟨c⟩ hab hbc hac
      fin_cases a <;> fin_cases b <;> fin_cases c <;> simp_all
    by_cases hxy : x = y <;> by_cases hyz : y = z <;> by_cases hxz : x = z
    · simp [hxy, hyz, hxz]
    · exact absurd (hxy.trans hyz) hxz
    · exact absurd (hxy.symm.trans hxz) hyz
    · simp [hxy, hyz]
    · exact absurd (hxz.trans hyz.symm) hxy
    · simp [hxy, hyz]
    · simp [hxy, hyz, hxz, Ne.symm hyz, one_div, hhalf]
    · exact False.elim (h2card x y z hxy hyz hxz)
  have hzero_coc : (M.homogeneousCochains.d 1 2).hom (0 : M.homogeneousCochains.X 1) = 0 := by simp
  obtain ⟨g, hg0, hginj⟩ := trivial_homology_one_embed
    (fun b : Bool => if b then φ0 else 0)
    (fun b => by cases b; exact hzero_coc; exact hφ0_coc)
  obtain ⟨c1, hc1⟩ := hcoh.2 2 (by norm_num) (g true)
  have hg_zero : g true = 0 := by
    rw [← hc1]
    exact htwo_coh c1
  have hf_zero : g false = 0 := hg0 false rfl
  have hφ0_eq : φ0 = 0 := by
    have h := hginj true false (hg_zero.trans hf_zero.symm)
    simpa using h
  have hval := congrFun (congrFun (congrArg (fun u : M.homogeneousCochains.X 1 => fun a b => u.1 a b) hφ0_eq)
    (G2.of 0)) (G2.of 1)
  change (if G2.of 0 = G2.of 1 then (0 : Disc (AddCircle (1 : ℚ))) else Disc.of (QuotientAddGroup.mk (1 / 2 : ℚ))) = 0 at hval
  have hhalf0 : (QuotientAddGroup.mk (1 / 2 : ℚ) : AddCircle (1 : ℚ)) = 0 := by
    have : Disc.of (QuotientAddGroup.mk (1 / 2 : ℚ)) = (0 : Disc (AddCircle (1 : ℚ))) := by
      simpa using hval
    exact congrArg Disc.val this
  rw [AddCircle.coe_eq_zero_iff] at hhalf0
  obtain ⟨n, hn⟩ := hhalf0
  apply_fun (fun q : ℚ => q.den) at hn
  rw [zsmul_one, Rat.den_intCast] at hn
  norm_num at hn

private lemma finite_of_fg_of_two_smul (A : Type) [AddCommGroup A] (hfg : FinitelyGenerated A)
    (h2 : ∀ a : A, (2 : ℕ) • a = 0) : Finite A := by
  classical
  obtain ⟨s, hs⟩ := hfg
  let T : Set A := {a | ∃ t ⊆ s, a = ∑ x ∈ t, x}
  have hT_fin : T.Finite := by
    refine (s.powerset.image (fun t => ∑ x ∈ t, x)).finite_toSet.subset ?_
    rintro a ⟨t, ht, rfl⟩
    exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨t, Finset.mem_powerset.mpr ht, rfl⟩)
  let Tsub : AddSubgroup A :=
    { carrier := T
      zero_mem' := ⟨∅, Finset.empty_subset s, by simp⟩
      add_mem' := by
        rintro a b ⟨t₁, ht₁, rfl⟩ ⟨t₂, ht₂, rfl⟩
        refine ⟨symmDiff t₁ t₂, fun x hx => ?_, ?_⟩
        · rcases Finset.mem_symmDiff.mp hx with ⟨h, _⟩ | ⟨h, _⟩
          · exact ht₁ h
          · exact ht₂ h
        · have h1 : (∑ x ∈ t₁, x) = (∑ x ∈ t₁ \ t₂, x) + ∑ x ∈ t₁ ∩ t₂, x := by
            rw [← Finset.sum_sdiff (Finset.inter_subset_left (s₁ := t₁) (s₂ := t₂))]
            congr 2; ext; simp
          have h2' : (∑ x ∈ t₂, x) = (∑ x ∈ t₂ \ t₁, x) + ∑ x ∈ t₁ ∩ t₂, x := by
            rw [← Finset.sum_sdiff (Finset.inter_subset_right (s₁ := t₁) (s₂ := t₂))]
            congr 2; ext; simp
          have hdisj : Disjoint (t₁ \ t₂) (t₂ \ t₁) := disjoint_sdiff_sdiff
          rw [h1, h2', add_add_add_comm, ← two_nsmul, h2, add_zero, ← Finset.sum_union hdisj]
          rfl
      neg_mem' := by
        intro a ha
        have hneg : -a = a := by
          have := h2 a
          rw [two_nsmul] at this
          exact (eq_neg_of_add_eq_zero_left this).symm
        rwa [hneg] }
  have hsub : (s : Set A) ⊆ Tsub := by
    intro x hx
    exact ⟨{x}, Finset.singleton_subset_iff.mpr hx, by simp⟩
  have htop : AddSubgroup.closure (s : Set A) ≤ Tsub := (AddSubgroup.closure_le Tsub).mpr hsub
  rw [hs] at htop
  exact Set.finite_univ_iff.mp (hT_fin.subset fun a _ => htop trivial)

private lemma finite_of_isSubquotientOf_fg_of_two_smul (A : Type) [AddCommGroup A]
    (hsq : IsSubquotientOf FinitelyGenerated A) (h2 : ∀ a : A, (2 : ℕ) • a = 0) : Finite A := by
  obtain ⟨B, hB, hfgB, S, f, hf⟩ := hsq
  have : Module.Finite ℤ B := Module.Finite.iff_addGroup_fg.mpr hfgB
  have hfgS : AddGroup.FG S := by
    have hfg : S.toIntSubmodule.FG := IsNoetherian.noetherian S.toIntSubmodule
    exact Module.Finite.iff_addGroup_fg.mp (Module.Finite.iff_fg.mpr hfg)
  have hfgA : AddGroup.FG A := AddGroup.fg_of_surjective hf
  exact finite_of_fg_of_two_smul A hfgA h2

private lemma not_holds_fg_subquotient :
    ¬ HoldsInCohomology.{0} FinitelyGenerated (IsSubquotientOf FinitelyGenerated) := by
  intro hholds
  let G := ℕ → G2
  let M := TopRep.of (ContRepresentation.trivial ℤ G (Disc (ZMod 2)))
  have hcont : Continuous (fun p : G × M ↦ M.ρ p.1 p.2) := continuous_snd
  have hfinM : Finite M := Finite.of_injective Disc.val fun x y h => by
    cases x; cases y; cases h; rfl
  have hM : FinitelyGenerated M := @AddGroup.fg_of_finite M _ hfinM
  have hcoh := hholds G M hcont hM 1
  have h2_coc : ∀ φ : M.homogeneousCochains.X 1,
      (M.homogeneousCochains.d 1 2).hom φ = 0 → (2 : ℕ) • φ = 0 := by
    intro φ _
    apply Subtype.ext; ext x y
    change (2 : ℕ) • φ.1 x y = 0
    apply congrArg Disc.of
    change (2 : ℕ) • (φ.1 x y).val = 0
    have : (2 : ℕ) • (φ.1 x y).val = ((2 : ZMod 2) * (φ.1 x y).val) := by
      rw [nsmul_eq_mul, Nat.cast_ofNat]
    rw [this]
    have h2z : (2 : ZMod 2) = 0 := by decide
    rw [h2z, zero_mul]
  have h2_coh : ∀ c : continuousCohomology 1 M, (2 : ℕ) • c = 0 :=
    trivial_homology_one_two_smul h2_coc
  have hfin : Finite (continuousCohomology 1 M) :=
    finite_of_isSubquotientOf_fg_of_two_smul (continuousCohomology 1 M) hcoh h2_coh
  let φ_n (n : ℕ) : C(G, C(G, Disc (ZMod 2))) :=
    ⟨fun x => ⟨fun y => Disc.of ((y n).val - (x n).val),
      (continuous_of_discreteTopology (f := fun g : G2 => Disc.of (g.val - (x n).val))).comp
        (continuous_apply n)⟩,
      by
        rw [continuous_iff_continuousAt]
        intro x
        rw [ContinuousAt]
        have hev : ∀ᶠ x' in nhds x, (⟨fun y => Disc.of ((y n).val - (x' n).val),
            (continuous_of_discreteTopology (f := fun g : G2 => Disc.of (g.val - (x' n).val))).comp
              (continuous_apply n)⟩ : C(G, Disc (ZMod 2))) =
            ⟨fun y => Disc.of ((y n).val - (x n).val),
              (continuous_of_discreteTopology (f := fun g : G2 => Disc.of (g.val - (x n).val))).comp
                (continuous_apply n)⟩ := by
          have hop : IsOpen ((fun p : G => p n) ⁻¹' {x n}) :=
            (isOpen_discrete {x n}).preimage (continuous_apply n)
          filter_upwards [hop.mem_nhds (rfl : x ∈ (fun p : G => p n) ⁻¹' {x n})] with x' hx'
          ext y
          simp only [Set.mem_preimage, Set.mem_singleton_iff] at hx'
          simp [hx']
        exact Filter.Tendsto.congr' (Filter.Eventually.mono hev fun _ h => h.symm) tendsto_const_nhds⟩
  have hφ_inv (n : ℕ) : φ_n n ∈ (M.resolutionX 2).ρ.invariants := by
    rw [ContRepresentation.mem_invariants]
    intro g
    ext x y
    change Disc.of (((g⁻¹ * y) n).val - ((g⁻¹ * x) n).val) = Disc.of ((y n).val - (x n).val)
    apply congrArg Disc.of
    change ((g n).val + (y n).val) - ((g n).val + (x n).val) = (y n).val - (x n).val
    ring
  let φ_pt (n : ℕ) : M.homogeneousCochains.X 1 := ⟨φ_n n, hφ_inv n⟩
  have hφ_coc (n : ℕ) : (M.homogeneousCochains.d 1 2).hom (φ_pt n) = 0 := by
    rw [trivial_cocycle_of_d_eq_zero (φ_pt n)]
    intro x y z
    apply congrArg Disc.of
    change ((z n).val - (y n).val) - (((z n).val - (x n).val) - ((y n).val - (x n).val)) = 0
    ring
  obtain ⟨inj, _, hinj_f⟩ := trivial_homology_one_embed φ_pt hφ_coc
  have hinj : Function.Injective inj := by
    intro n m hnm
    have hker : φ_pt n = φ_pt m := hinj_f n m hnm
    let y : G := fun k => if k = n then G2.of 1 else G2.of 0
    have hev := congrFun (congrFun (congrArg (fun u : M.homogeneousCochains.X 1 => fun a b => (u.1 a b).val) hker) 1) y
    change (y n).val - ((1 : G) n).val = (y m).val - ((1 : G) m).val at hev
    by_contra hne
    have h1n : ((1 : G) n).val = 0 := rfl
    have h1m : ((1 : G) m).val = 0 := rfl
    have h1 : (y n).val - ((1 : G) n).val = 1 := by
      rw [h1n, sub_zero]
      simp [y]
    have h2 : (y m).val - ((1 : G) m).val = 0 := by
      rw [h1m, sub_zero]
      simp [y, Ne.symm hne]
    rw [h1, h2] at hev
    exact one_ne_zero hev
  exact (Finite.false (α := ℕ) (Finite.of_injective inj hinj))

theorem OMA.solution : type_of% @OMA.S_mo_293326.main := by
  refine ⟨not_holds_torsion_torsion, ?_, ?_, ?_, ?_, not_holds_fg_subquotient⟩
  · intro G _ _ _ _ _ _ M _ _ hM i
    exact torsion_embeds_torsionDivisible _ (torsion_continuousCohomology M hM.1 i)
  · intro G _ _ _ _ _ _ M _ _ hM i
    exact isSubquotientOf_of_isSubgroupOf _ _
      (torsion_embeds_torsionDivisible _ (torsion_continuousCohomology M hM.1 i))
  · intro h4'
    apply not_holds_fg_subquotient
    intro G _ _ _ _ _ _ M _ hcont hM i
    exact isSubquotientOf_of_isSubgroupOf _ _
      ⟨continuousCohomology i M, inferInstance, h4' G M hcont hM i, AddMonoidHom.id _, fun _ _ h => h⟩
  · intro h5'
    apply not_holds_fg_subquotient
    intro G _ _ _ _ _ _ M _ hcont hM i
    exact isSubquotientOf_of_isSubgroupOf _ _ (h5' G M hcont hM i)
