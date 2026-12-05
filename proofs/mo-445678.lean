import OMAStatements.S_mo_445678

universe v

/-!
# Failure of coherent flat exhaustion over the dual numbers

Take a field k, A = k[ε]/ε² and B = A[t]/t². The projective k-scheme
Spec(k[t]/t²) is a doubled point in the projective line, and its base change
to A is Spec B. On Spec B the module below defines a quasi-coherent sheaf
flat over A. Finite B-submodules give its coherent subsheaves. Thus showing
that no coherent A-flat subsheaf contains the specified section disproves
both of Yikun Qiao's proposed filtered colimit assertions.

The sheaf corresponds to a free A-module on the natural numbers. The
endomorphism given by t is ε times the shift of its free basis.

Source: https://mathoverflow.net/questions/445678
Formalization: Maurizio Parton with Codex.
-/

open TrivSqZeroExt


namespace FlatExhaustion

noncomputable section

variable {k : Type v} [Field k]

abbrev Base (k : Type v) := TrivSqZeroExt k k

abbrev DoubledPoint (k : Type v) := TrivSqZeroExt (Base k) (Base k)

abbrev FreeModule (k : Type v) [Field k] := ℕ →₀ Base k

def epsilon : Base k := inr 1

def parameter : DoubledPoint k := inr 1

def shift : Module.End (Base k) (FreeModule k) :=
  Finsupp.lmapDomain (Base k) (Base k) Nat.succ

def step : Module.End (Base k) (FreeModule k) := (epsilon : Base k) • (shift (k := k))

def stepMultiples : Base k →ₗ[Base k] Module.End (Base k) (FreeModule k) :=
  LinearMap.toSpanSingleton _ _ (step (k := k))

def representation : DoubledPoint k →ₐ[Base k] Module.End (Base k) (FreeModule k) :=
  TrivSqZeroExt.liftEquivOfComm ⟨stepMultiples (k := k), by
    intro a b
    apply LinearMap.ext
    intro x
    change a • ((epsilon : Base k) • shift (b • ((epsilon : Base k) • shift x))) = 0
    rw [map_smul, map_smul]
    have h : (epsilon : Base k) * epsilon = 0 := inr_mul_inr k 1 1
    calc
      _ = (a * b * (epsilon * epsilon)) • shift (shift x) := by
        simp only [smul_smul]
        congr 1
        ring
      _ = 0 := by simp [h]⟩

instance : Module (DoubledPoint k) (FreeModule k) :=
  Module.compHom (FreeModule k) (representation (k := k)).toRingHom

instance : IsScalarTower (Base k) (DoubledPoint k) (FreeModule k) :=
  IsScalarTower.of_algebraMap_smul (A := DoubledPoint k) fun a x => by
    change representation (algebraMap (Base k) (DoubledPoint k) a) x = a • x
    rw [AlgHom.commutes, Module.algebraMap_end_apply]

end

end FlatExhaustion

open Set TrivSqZeroExt

namespace FlatExhaustion

variable {k : Type v} [Field k]

private theorem epsilon_mul (a : Base k) : epsilon * a = inr a.fst := by
  ext <;> simp [epsilon, snd_mul]

private instance : IsLocalRing (Base k) := by
  apply IsLocalRing.of_nonunits_add
  intro a b ha hb hab
  change ¬ IsUnit a at ha
  change ¬ IsUnit b at hb
  rw [isUnit_iff_isUnit_fst, isUnit_iff_ne_zero] at ha hb hab
  simp [not_not.mp ha, not_not.mp hb] at hab

private instance : Module.Finite (Base k) (DoubledPoint k) := by
  classical
  refine ⟨⟨{1, parameter}, eq_top_iff.2 ?_⟩⟩
  intro x _
  have hx : x = x.fst • (1 : DoubledPoint k) + x.snd • parameter := by
    ext <;> simp [parameter]
  rw [hx]
  exact Submodule.add_mem _ (Submodule.smul_mem _ _
    (Submodule.subset_span (by simp))) (Submodule.smul_mem _ _
    (Submodule.subset_span (by simp)))

private theorem parameter_smul (x : FreeModule k) :
    (parameter : DoubledPoint k) • x = (epsilon : Base k) • shift x := by
  change representation parameter x = step x
  have he : representation (inr (1 : Base k)) = stepMultiples 1 := by
    rw [representation, TrivSqZeroExt.liftEquivOfComm_apply, TrivSqZeroExt.lift_apply_inr]
  rw [parameter, he, stepMultiples, LinearMap.toSpanSingleton_apply_one]

private theorem epsilon_preimage {M : Type v} [AddCommGroup M] [Module (Base k) M]
    [Module.Finite (Base k) M] [Module.Flat (Base k) M] {x : M}
    (hx : (epsilon : Base k) • x = 0) : ∃ y : M, (epsilon : Base k) • y = x := by
  letI : Module.Free (Base k) M := Module.free_of_flat_of_isLocalRing
  let b := Module.Free.chooseBasis (Base k) M
  have hc : ∀ i, (b.repr x i).fst = 0 := by
    intro i
    have hh := congrArg (fun v => b.repr v i) hx
    simp only [map_smul, Finsupp.smul_apply, map_zero, Finsupp.zero_apply, smul_eq_mul,
      epsilon_mul] at hh
    exact congrArg TrivSqZeroExt.snd hh
  let toFirst (a : Base k) : Base k := inl a.snd
  have hzero : toFirst 0 = 0 := by simp [toFirst]
  let y := (b.repr x).mapRange toFirst hzero
  refine ⟨b.repr.symm y, b.repr.injective ?_⟩
  rw [map_smul, LinearEquiv.apply_symm_apply]
  apply Finsupp.ext
  intro i
  change (epsilon : Base k) * y i = b.repr x i
  have hy : (y i).fst = (b.repr x i).snd := by
    change (Finsupp.mapRange toFirst hzero (b.repr x) i).fst = _
    rw [Finsupp.mapRange_apply]
    rfl
  rw [epsilon_mul, hy]
  exact TrivSqZeroExt.ext (by simp [hc i]) (by simp)

private theorem allCoordinates (N : Submodule (DoubledPoint k) (FreeModule k))
    [Module.Finite (Base k) N] [Module.Flat (Base k) N]
    (h : (Finsupp.single 0 1 : FreeModule k) ∈ N) :
    ∀ n : ℕ, ∃ x : N, ((x : FreeModule k) n).fst = 1 := by
  intro n
  induction n with
  | zero =>
      exact ⟨⟨Finsupp.single 0 1, h⟩, by simp⟩
  | succ n ih =>
      obtain ⟨x, hx⟩ := ih
      let t : N := ⟨(parameter : DoubledPoint k) • (x : FreeModule k), N.smul_mem _ x.property⟩
      have hnext : (epsilon : Base k) • t = 0 := by
        apply Subtype.ext
        change (epsilon : Base k) • (parameter • (x : FreeModule k)) = 0
        rw [parameter_smul, smul_smul, show (epsilon : Base k) * epsilon = 0 from inr_mul_inr k 1 1,
          zero_smul]
      obtain ⟨y, hy⟩ := epsilon_preimage (k := k) (M := N) (x := t) hnext
      refine ⟨y, ?_⟩
      have hc := congrArg (fun z : N => (z : FreeModule k) n.succ) hy
      change ((epsilon : Base k) • (y : FreeModule k)) n.succ =
        (parameter • (x : FreeModule k)) n.succ at hc
      rw [parameter_smul, Finsupp.smul_apply, Finsupp.smul_apply, smul_eq_mul, smul_eq_mul,
        epsilon_mul, epsilon_mul] at hc
      have hh := congrArg TrivSqZeroExt.snd hc
      simpa [shift, Finsupp.lmapDomain_apply, Finsupp.mapDomain_apply Nat.succ_injective, hx]
        using hh

private theorem finiteSupport (N : Submodule (DoubledPoint k) (FreeModule k))
    [Module.Finite (Base k) N] : ∃ n : ℕ, ∀ x : N, (x : FreeModule k) n = 0 := by
  classical
  obtain ⟨S, hS⟩ := (Module.Finite.fg_top (R := Base k) (M := N))
  let T := S.biUnion fun x => (x : FreeModule k).support
  let n := T.sup id + 1
  refine ⟨n, ?_⟩
  let f : N →ₗ[Base k] Base k :=
    (Finsupp.lapply n).comp (N.restrictScalars (Base k)).subtype
  have hg : Submodule.span (Base k) (↑S : Set N) ≤ LinearMap.ker f := by
    apply Submodule.span_le.2
    intro x hx
    apply LinearMap.mem_ker.2
    change (x : FreeModule k) n = 0
    apply Finsupp.notMem_support_iff.1
    intro hn
    have hnT : n ∈ T := Finset.mem_biUnion.2 ⟨x, hx, hn⟩
    have hle : n ≤ T.sup id := Finset.le_sup (f := id) hnT
    exact Nat.not_succ_le_self _ hle
  rw [hS] at hg
  intro x
  exact LinearMap.mem_ker.1 (hg Submodule.mem_top)

end FlatExhaustion

open FlatExhaustion

theorem algebraicCounterexample : ∀ (k : Type v) [Field k],
    Module.Flat (Base k) (FreeModule k) ∧
    ∀ N : Submodule (DoubledPoint k) (FreeModule k),
      Module.Finite (DoubledPoint k) N → Module.Flat (Base k) N →
      (Finsupp.single 0 1 : FreeModule k) ∉ N := by
  intro k hk
  letI : Field k := hk
  refine ⟨Module.Flat.of_free, ?_⟩
  intro N hfinite hflat hfirst
  letI : Module.Finite (DoubledPoint k) N := hfinite
  letI : Module.Flat (Base k) N := hflat
  letI : Module.Finite (Base k) N := Module.Finite.trans (DoubledPoint k) N
  obtain ⟨n, hn⟩ := finiteSupport N
  obtain ⟨x, hx⟩ := allCoordinates N hfirst n
  simp [hn x] at hx

namespace FlatExhaustion

open TrivSqZeroExt TopologicalSpace

private theorem sqzero_of_fst_zero {R : Type v} [CommRing R]
    (x : TrivSqZeroExt R R) (hx : x.fst = 0) : x ^ 2 = 0 := by
  rw [pow_two]
  apply TrivSqZeroExt.ext <;> simp [hx, snd_mul]

private theorem base_prime_membership {k : Type v} [Field k]
    (P : PrimeSpectrum (Base k)) (x : Base k) : x ∈ P.asIdeal ↔ x.fst = 0 := by
  constructor
  · intro hx
    by_contra hn
    exact P.asIdeal.notMem_of_isUnit (isUnit_iff_isUnit_fst.mpr (isUnit_iff_ne_zero.mpr hn)) hx
  · intro hx
    apply (P.isPrime.pow_mem_iff_mem 2 (by decide)).1
    simp [sqzero_of_fst_zero x hx]

private theorem doubled_prime_membership {k : Type v} [Field k]
    (P : PrimeSpectrum (DoubledPoint k)) (x : DoubledPoint k) :
    x ∈ P.asIdeal ↔ x.fst.fst = 0 := by
  constructor
  · intro hx
    by_contra hn
    have hu : IsUnit x := isUnit_iff_isUnit_fst.mpr
      (isUnit_iff_isUnit_fst.mpr (isUnit_iff_ne_zero.mpr hn))
    exact P.asIdeal.notMem_of_isUnit hu hx
  · intro hx
    have hs : (x ^ 2).fst = 0 := by
      change x.fst ^ 2 = 0
      exact sqzero_of_fst_zero x.fst hx
    apply (P.isPrime.pow_mem_iff_mem 4 (by decide)).1
    have he : x ^ 4 = 0 := by
      change x ^ (2 * 2) = 0
      rw [pow_mul]
      exact sqzero_of_fst_zero (x ^ 2) hs
    simp [he]

instance base_spectrum_subsingleton {k : Type v} [Field k] : Subsingleton (PrimeSpectrum (Base k)) :=
  ⟨fun P Q => PrimeSpectrum.ext (Ideal.ext fun x =>
    (base_prime_membership P x).trans (base_prime_membership Q x).symm)⟩

instance doubled_spectrum_subsingleton {k : Type v} [Field k] :
    Subsingleton (PrimeSpectrum (DoubledPoint k)) :=
  ⟨fun P Q => PrimeSpectrum.ext (Ideal.ext fun x =>
    (doubled_prime_membership P x).trans (doubled_prime_membership Q x).symm)⟩

theorem opens_eq_bot_or_top {X : Type v} [TopologicalSpace X] [Subsingleton X]
    (U : Opens X) : U = ⊥ ∨ U = ⊤ := by
  by_cases h : ∃ x, x ∈ U
  · right
    obtain ⟨x, hx⟩ := h
    ext y
    simp [Subsingleton.elim y x, hx]
  · left
    ext y
    exact iff_of_false (fun hy => h ⟨y, hy⟩) (by simp)

private theorem finite_trivSqZeroExt (R M : Type v) [Finite R] [Finite M] :
    Finite (TrivSqZeroExt R M) :=
  Finite.of_injective (fun x : TrivSqZeroExt R M => (x.fst, x.snd))
    (fun _ _ h => TrivSqZeroExt.ext (congrArg Prod.fst h) (congrArg Prod.snd h))

private theorem noetherian_of_finite (R : Type v) [CommRing R] [Finite R] : IsNoetherianRing R :=
  ⟨fun _ => Submodule.FG.of_finite⟩

instance base_noetherian {k : Type v} [Field k] [Finite k] : IsNoetherianRing (Base k) := by
  letI : Finite (Base k) := finite_trivSqZeroExt k k
  exact noetherian_of_finite (Base k)

instance doubled_noetherian {k : Type v} [Field k] [Finite k] : IsNoetherianRing (DoubledPoint k) := by
  letI : Finite (Base k) := finite_trivSqZeroExt k k
  letI : Finite (DoubledPoint k) := finite_trivSqZeroExt (Base k) (Base k)
  exact noetherian_of_finite (DoubledPoint k)

end FlatExhaustion

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry


namespace FlatExhaustion

noncomputable section

/-- Restriction to quasi-coherent modules turns global sections on an affine scheme into
an equivalence. In particular it takes a colimit with quasi-coherent inputs and tip to a colimit. -/
def globalSectionsColimit {R : CommRingCat.{v}} {I : Type v} [Category.{v} I]
    {D : I ⥤ (Spec R).Modules} (c : Cocone D) (hc : IsColimit c)
    (hD : ∀ i, (D.obj i).IsQuasicoherent) (hpt : c.pt.IsQuasicoherent) :
    IsColimit ((moduleSpecΓFunctor (R := R)).mapCocone c) := by
  let P := SheafOfModules.isQuasicoherent (Spec R).ringCatSheaf
  let D' := P.lift D hD
  let c' : Cocone D' :=
    { pt := ⟨c.pt, hpt⟩
      ι :=
        { app := fun i => ⟨c.ι.app i⟩
          naturality := fun i j f => ObjectProperty.hom_ext _ (c.ι.naturality f) } }
  have hc' : IsColimit c' := isColimitOfReflects P.ι (show IsColimit (P.ι.mapCocone c') from hc)
  exact isColimitOfPreserves (tildeEquiv (R := R)).inverse hc'

theorem globalSectionsJointlySurjective {R : CommRingCat.{v}} {I : Type v} [Category.{v} I]
    [IsFiltered I] {D : I ⥤ (Spec R).Modules} (c : Cocone D) (hc : IsColimit c)
    (hD : ∀ i, (D.obj i).IsQuasicoherent) (hpt : c.pt.IsQuasicoherent)
    (x : (moduleSpecΓFunctor (R := R)).obj c.pt) :
    ∃ (i : I) (y : (moduleSpecΓFunctor (R := R)).obj (D.obj i)),
      (moduleSpecΓFunctor (R := R)).map (c.ι.app i) y = x := by
  let Γ := moduleSpecΓFunctor (R := R)
  have hΓ := globalSectionsColimit c hc hD hpt
  exact Types.jointly_surjective_of_isColimit
    (isColimitOfPreserves (forget (ModuleCat R)) hΓ) x

theorem finiteSectionsOfEpiFree {R : CommRingCat.{v}} (M : (Spec R).Modules) [M.IsQuasicoherent]
    (I : Type v) [Finite I] (π : SheafOfModules.free I ⟶ M) [Epi π] :
    Module.Finite R ((moduleSpecΓFunctor (R := R)).obj M) := by
  let F := tilde.functor R
  haveI : IsIso M.fromTildeΓ := (isQuasicoherent_iff_isIso_fromTildeΓ M).mp inferInstance
  let e := tildeFinsupp (R := R) I
  let o := asIso M.fromTildeΓ
  let p := e.hom ≫ π ≫ o.inv
  have ho : Epi o.inv := @IsIso.epi_of_iso _ _ _ _ o.inv o.isIso_inv
  have he : Epi e.hom := @IsIso.epi_of_iso _ _ _ _ e.hom e.isIso_hom
  have hπ : Epi (π ≫ o.inv) := epi_comp' ‹Epi π› ho
  haveI : Epi p := epi_comp' he hπ
  obtain ⟨q, hq⟩ := F.map_surjective p
  have he : Epi (F.map q) := hq.symm ▸ inferInstanceAs (Epi p)
  haveI : Epi q := F.epi_of_epi_map he
  exact Module.Finite.of_surjective q.hom ((ModuleCat.epi_iff_surjective q).1 inferInstance)

private def restrictEquivalence {X Y : Scheme.{v}} (e : X ≅ Y) : Y.Modules ≌ X.Modules :=
  CategoryTheory.Equivalence.mk (Scheme.Modules.restrictFunctor e.hom) (Scheme.Modules.restrictFunctor e.inv)
    (Scheme.Modules.restrictFunctorId.symm ≪≫ Scheme.Modules.restrictFunctorCongr e.inv_hom_id.symm
      ≪≫ Scheme.Modules.restrictFunctorComp e.inv e.hom)
    ((Scheme.Modules.restrictFunctorComp e.hom e.inv).symm ≪≫
      Scheme.Modules.restrictFunctorCongr e.hom_inv_id ≪≫ Scheme.Modules.restrictFunctorId)

private theorem overTopIsEquivalence (X : Scheme.{v}) :
    (SheafOfModules.overFunctor.{v} X.ringCatSheaf (⊤ : X.Opens)).IsEquivalence := by
  let F := SheafOfModules.overFunctor.{v} X.ringCatSheaf (⊤ : X.Opens)
  let G := (Scheme.Modules.overEquiv (⊤ : X.Opens)).functor
  have hRestrict : (Scheme.Modules.restrictFunctor (⊤ : X.Opens).ι).IsEquivalence :=
    (restrictEquivalence X.topIso).isEquivalence_functor
  haveI : (F ⋙ G).IsEquivalence :=
    (Functor.isEquivalence_iff_of_iso (Scheme.Modules.overFunctorEquiv (⊤ : X.Opens))).2 hRestrict
  exact Functor.isEquivalence_of_comp_right F G

private theorem finiteSectionsOfGeneratorsAtTop {R : CommRingCat.{v}} (M : (Spec R).Modules)
    [M.IsQuasicoherent] (U : (Spec R).Opens) (hU : U = ⊤)
    (gen : (M.over U).GeneratingSections) [gen.IsFiniteType] :
    Module.Finite R ((moduleSpecΓFunctor (R := R)).obj M) := by
  subst U
  let X := Spec R
  let F := SheafOfModules.overFunctor.{v} X.ringCatSheaf (⊤ : X.Opens)
  letI : F.IsEquivalence := overTopIsEquivalence X
  let eFree : F.obj (SheafOfModules.free (R := X.ringCatSheaf) gen.I) ≅
      SheafOfModules.free (R := X.ringCatSheaf.over ⊤) gen.I :=
    PreservesCoproduct.iso F (fun _ : gen.I => SheafOfModules.unit X.ringCatSheaf)
  let q := eFree.hom ≫ gen.π
  obtain ⟨p, hp⟩ := F.map_surjective q
  haveI : Epi p := F.epi_of_epi_map (hp.symm ▸ inferInstanceAs (Epi q))
  exact finiteSectionsOfEpiFree M gen.I p

theorem finiteSectionsOnOnePoint {R : CommRingCat.{v}} [Subsingleton (Spec R)] [Nonempty (Spec R)]
    (M : (Spec R).Modules) (hM : OMA.S_mo_445678.IsCoherent M) :
    Module.Finite R ((moduleSpecΓFunctor (R := R)).obj M) := by
  classical
  letI := hM.1
  letI := hM.2
  let X := Spec R
  obtain ⟨G, hG⟩ := hM.2.exists_localGeneratorsData
  let x : X := Classical.choice inferInstance
  have hcover := (Opens.coversTop_iff _ G.X).1 G.coversTop
  have hx : x ∈ ⨆ i, G.X i := by rw [hcover]; trivial
  obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp hx
  have hatTop : G.X i = ⊤ := (opens_eq_bot_or_top (G.X i)).resolve_left (fun h => by simpa [h] using hi)
  letI := hG.isFiniteType i
  exact finiteSectionsOfGeneratorsAtTop M (G.X i) hatTop (G.generators i)

end

end FlatExhaustion

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry


namespace FlatExhaustion

noncomputable section

/-- Global sections under the affine equivalence and ordinary global sections have
the same additive group. The two scalar actions are related by `ΓSpecIso`. -/
def globalSectionsSemilinear {A B : CommRingCat.{v}} (φ : A ⟶ B) (M : (Spec B).Modules) :
    letI : Module Γ(Spec A, ⊤) Γ(M, ⊤) := Module.compHom Γ(M, ⊤) (Spec.map φ).appTop.hom
    let e := (Scheme.ΓSpecIso A).symm.commRingCatIsoToRingEquiv
    @LinearEquiv A Γ(Spec A, ⊤) _ _ e.toRingHom e.symm.toRingHom
      (RingHomInvPair.of_ringEquiv e) (RingHomInvPair.of_ringEquiv_symm e)
      ((ModuleCat.restrictScalars φ.hom).obj ((moduleSpecΓFunctor (R := B)).obj M))
      Γ(M, ⊤) _ _ _ _ := by
  letI : Module Γ(Spec A, ⊤) Γ(M, ⊤) := Module.compHom Γ(M, ⊤) (Spec.map φ).appTop.hom
  let e := (Scheme.ΓSpecIso A).symm.commRingCatIsoToRingEquiv
  haveI : RingHomInvPair e.toRingHom e.symm.toRingHom := RingHomInvPair.of_ringEquiv e
  haveI : RingHomInvPair e.symm.toRingHom e.toRingHom := RingHomInvPair.of_ringEquiv_symm e
  refine { toEquiv := Equiv.refl _, map_add' := fun _ _ => rfl, map_smul' := ?_ }
  intro a m
  let x : Γ(M, ⊤) := m
  change (Scheme.ΓSpecIso B).inv (φ a) • x =
    (Spec.map φ).appTop ((Scheme.ΓSpecIso A).inv a) • x
  exact congrArg (· • x) <| congrArg (fun f : A ⟶ Γ(Spec B, ⊤) => f a)
    (Scheme.ΓSpecIso_inv_naturality φ)

theorem topFlatOfFreeSections {A B : CommRingCat.{v}} (φ : A ⟶ B) (M : (Spec B).Modules)
    [Module.Free A ((ModuleCat.restrictScalars φ.hom).obj ((moduleSpecΓFunctor (R := B)).obj M))] :
    letI : Module Γ(Spec A, ⊤) Γ(M, ⊤) := Module.compHom Γ(M, ⊤) (Spec.map φ).appTop.hom
    Module.Flat Γ(Spec A, ⊤) Γ(M, ⊤) := by
  letI : Module Γ(Spec A, ⊤) Γ(M, ⊤) := Module.compHom Γ(M, ⊤) (Spec.map φ).appTop.hom
  let e := (Scheme.ΓSpecIso A).symm.commRingCatIsoToRingEquiv
  haveI : RingHomInvPair e.toRingHom e.symm.toRingHom := RingHomInvPair.of_ringEquiv e
  haveI : RingHomInvPair e.symm.toRingHom e.toRingHom := RingHomInvPair.of_ringEquiv_symm e
  haveI : Module.Free Γ(Spec A, ⊤) Γ(M, ⊤) :=
    Module.Free.of_equiv (σ := e.toRingHom) (σ' := e.symm.toRingHom) (globalSectionsSemilinear φ M)
  exact Module.Flat.of_free

theorem freeSectionsOfTopFlat {A B : CommRingCat.{v}} [IsLocalRing A] [Finite B]
    (φ : A ⟶ B) (M : (Spec B).Modules)
    [Module.Finite B ((moduleSpecΓFunctor (R := B)).obj M)]
    (h : letI : Module Γ(Spec A, ⊤) Γ(M, ⊤) := Module.compHom Γ(M, ⊤) (Spec.map φ).appTop.hom
      Module.Flat Γ(Spec A, ⊤) Γ(M, ⊤)) :
    Module.Free A ((ModuleCat.restrictScalars φ.hom).obj ((moduleSpecΓFunctor (R := B)).obj M)) := by
  letI : Module Γ(Spec A, ⊤) Γ(M, ⊤) := Module.compHom Γ(M, ⊤) (Spec.map φ).appTop.hom
  haveI : IsLocalRing Γ(Spec A, ⊤) := (Scheme.ΓSpecIso A).symm.commRingCatIsoToRingEquiv.isLocalRing
  haveI : Finite Γ(M, ⊤) := by
    change Finite ((moduleSpecΓFunctor (R := B)).obj M)
    exact Module.finite_of_finite B
  letI : Module.Flat Γ(Spec A, ⊤) Γ(M, ⊤) := h
  haveI : Module.Free Γ(Spec A, ⊤) Γ(M, ⊤) := Module.free_of_flat_of_isLocalRing
  let e := (Scheme.ΓSpecIso A).symm.commRingCatIsoToRingEquiv
  haveI : RingHomInvPair e.toRingHom e.symm.toRingHom := RingHomInvPair.of_ringEquiv e
  haveI : RingHomInvPair e.symm.toRingHom e.toRingHom := RingHomInvPair.of_ringEquiv_symm e
  exact Module.Free.of_equiv (σ := e.symm.toRingHom) (σ' := e.toRingHom)
    (globalSectionsSemilinear φ M).symm

end

end FlatExhaustion

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry


namespace FlatExhaustion

open OMA.S_mo_445678

private theorem flatAtTopAppLE_iff {X S : Scheme.{v}} (f : X ⟶ S) (M : X.Modules)
    (h : ⊤ ≤ f ⁻¹ᵁ ⊤) :
    @Module.Flat Γ(S, ⊤) Γ(M, ⊤) _ _ (Module.compHom Γ(M, ⊤) (f.appLE ⊤ ⊤ h).hom) ↔
      @Module.Flat Γ(S, ⊤) Γ(M, ⊤) _ _ (Module.compHom Γ(M, ⊤) f.appTop.hom) := by
  have hmap : f.appLE ⊤ ⊤ h = f.appTop := f.appLE_eq_app (U := ⊤)
  exact Iff.of_eq (congrArg
    (fun g : Γ(S, ⊤) ⟶ Γ(X, ⊤) => @Module.Flat Γ(S, ⊤) Γ(M, ⊤) _ _ (Module.compHom Γ(M, ⊤) g.hom)) hmap)

theorem flatOverOfFreeSections {A B : CommRingCat.{v}} (φ : A ⟶ B) (M : (Spec B).Modules)
    [Subsingleton (Spec A)] [Subsingleton (Spec B)] [Nonempty (Spec B)]
    [Module.Free A ((ModuleCat.restrictScalars φ.hom).obj ((moduleSpecΓFunctor (R := B)).obj M))] :
    IsFlatOver (Spec.map φ) M := by
  intro U V h _ _
  rcases opens_eq_bot_or_top U with rfl | rfl
  · haveI : Subsingleton Γ(M, ⊥) := by
      have hzero (x : Γ(M, ⊥)) : x = 0 := by
        rw [← one_smul Γ(Spec B, ⊥) x, Subsingleton.elim (1 : Γ(Spec B, ⊥)) 0, zero_smul]
      exact ⟨fun x y => (hzero x).trans (hzero y).symm⟩
    letI : Algebra Γ(Spec A, V) Γ(Spec B, ⊥) := ((Spec.map φ).appLE V ⊥ h).hom.toAlgebra
    letI : Module Γ(Spec A, V) Γ(M, ⊥) := Module.compHom Γ(M, ⊥) (algebraMap _ Γ(Spec B, ⊥))
    exact Module.Flat.of_free
  · rcases opens_eq_bot_or_top V with rfl | rfl
    · have h' : (⊤ : (Spec B).Opens) ≤ ⊥ := by simpa using h
      exact (top_ne_bot (le_antisymm h' bot_le)).elim
    · exact (flatAtTopAppLE_iff (Spec.map φ) M h).2 (topFlatOfFreeSections φ M)

set_option maxHeartbeats 600000 in
theorem notFlatExhaustion : ¬ (type_of% @OMA.S_mo_445678.main.{v}) := by
  intro h
  letI : Fact (Nat.Prime 2) := ⟨by decide⟩
  let k := ULift.{v} (ZMod 2)
  let A := CommRingCat.of (Base k)
  let B := CommRingCat.of (DoubledPoint k)
  haveI : Subsingleton (Spec A) := base_spectrum_subsingleton
  haveI : Subsingleton (Spec B) := doubled_spectrum_subsingleton
  haveI : Finite (Base k) := finite_trivSqZeroExt k k
  haveI : Finite B := finite_trivSqZeroExt (Base k) (Base k)
  let φ : A ⟶ B := CommRingCat.ofHom (algebraMap (Base k) (DoubledPoint k))
  let F : ModuleCat B := ModuleCat.of B (FreeModule k)
  let M := tilde F
  let Γ := moduleSpecΓFunctor (R := B)
  let restrict := ModuleCat.restrictScalars φ.hom
  let eF : FreeModule k ≃ₗ[Base k] restrict.obj F :=
    { toEquiv := Equiv.refl _
      map_add' := fun _ _ => rfl
      map_smul' := fun a x => by
        change a • x = representation (algebraMap (Base k) (DoubledPoint k) a) x
        rw [AlgHom.commutes, Module.algebraMap_end_apply] }
  letI : Module.Free A (restrict.obj F) := Module.Free.of_equiv eF
  letI : Module.Free A ((ModuleCat.restrictScalars φ.hom).obj (Γ.obj M)) :=
    Module.Free.of_equiv ((restrict.mapIso (tilde.isoTop F)).toLinearEquiv)
  have hm := flatOverOfFreeSections φ M
  obtain ⟨I, hcat, hfilt, D, τ, hd, ⟨hc⟩⟩ := h.1 (Spec.map φ) M
    (inferInstanceAs ((tilde F).IsQuasicoherent)) hm
  letI : Category I := hcat
  letI : IsFiltered I := hfilt
  let e : F ≃ₗ[B] Γ.obj M := (tilde.isoTop F).toLinearEquiv
  let y : F := Finsupp.single 0 1
  obtain ⟨i, x, hx⟩ := globalSectionsJointlySurjective (Cocone.mk M τ) hc
    (fun j => (hd j).2.1.1) (by dsimp [M]; infer_instance) (e y)
  letI : (D.obj i).IsQuasicoherent := (hd i).2.1.1
  letI : Module.Finite B (Γ.obj (D.obj i)) := finiteSectionsOnOnePoint (D.obj i) (hd i).2.1
  letI : Module.Free A ((ModuleCat.restrictScalars φ.hom).obj (Γ.obj (D.obj i))) := by
    apply freeSectionsOfTopFlat φ
    have ht : (⊤ : (Spec B).Opens) ≤ Spec.map φ ⁻¹ᵁ (⊤ : (Spec A).Opens) := by simp
    exact (flatAtTopAppLE_iff (Spec.map φ) (D.obj i) ht).1
      ((hd i).2.2 ⊤ ⊤ ht (isAffineOpen_top _) (isAffineOpen_top _))
  let g : Γ.obj (D.obj i) →ₗ[B] F := e.symm.toLinearMap.comp (Γ.map (τ.app i)).hom
  let N := g.range
  have hmem : y ∈ N := by
    refine ⟨x, ?_⟩
    change e.symm ((Γ.map (τ.app i)) x) = y
    simpa using congrArg e.symm hx
  haveI : Mono (τ.app i) := (hd i).1
  letI : Γ.IsRightAdjoint := tilde.adjunction.isRightAdjoint
  have hg : Function.Injective g := e.symm.injective.comp
    ((ModuleCat.mono_iff_injective _).1 inferInstance : Function.Injective (Γ.map (τ.app i)))
  let eg : restrict.obj (Γ.obj (D.obj i)) ≃ₗ[A] N :=
    { toEquiv := (LinearEquiv.ofInjective g hg).toEquiv
      map_add' := (LinearEquiv.ofInjective g hg).map_add
      map_smul' := fun a m => by
        apply Subtype.ext
        let x : Γ.obj (D.obj i) := m
        change g ((algebraMap A B a) • x) = a • g x
        rw [map_smul, IsScalarTower.algebraMap_smul] }
  letI : Module.Flat A N := Module.Flat.of_linearEquiv eg.symm
  exact (algebraicCounterexample k).2 N inferInstance inferInstance hmem

end FlatExhaustion

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_445678.main) :=
  FlatExhaustion.notFlatExhaustion
