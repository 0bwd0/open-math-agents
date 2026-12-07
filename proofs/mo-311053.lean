import OMAStatements.S_mo_311053
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases

-- Problem: Periodicity of cohomology
-- Upstream: formal-conjectures statements/mo-311053.lean (declaration OMA.S_mo_311053.main)
-- Credit: @nithinlw

open CategoryTheory groupCohomology

namespace Mo311053Proof

noncomputable section

/-- Klein four-group `C₂ × C₂`. -/
private abbrev G := Multiplicative (ZMod 2 × ZMod 2)

private lemma G_mul_self (x : G) : x * x = 1 := by
  change Multiplicative.ofAdd (Multiplicative.toAdd x + Multiplicative.toAdd x) =
    Multiplicative.ofAdd (0 : ZMod 2 × ZMod 2)
  congr 1
  ext
  · exact CharTwo.add_self_eq_zero _
  · exact CharTwo.add_self_eq_zero _

private lemma G_inv_eq (x : G) : x⁻¹ = x :=
  inv_eq_of_mul_eq_one_right (G_mul_self x)

private lemma G_card : Fintype.card G = 4 := by
  simp [G]

/-- Augmentation ideal of `ℤ[G]` as a `ℤ`-submodule of `G → ℤ`. -/
private def IGSub : Submodule ℤ (G → ℤ) where
  carrier := {v : G → ℤ | ∑ x : G, v x = 0}
  add_mem' {a b} ha hb := by
    change ∑ x : G, (a x + b x) = 0
    rw [Finset.sum_add_distrib, ha, hb, add_zero]
  zero_mem' := by simp
  smul_mem' c x hx := by
    change ∑ g : G, c * x g = 0
    rw [← Finset.mul_sum, hx, mul_zero]

private abbrev IG := ↥IGSub

private def rhoI : Representation ℤ G IG where
  toFun g :=
    { toFun := fun v => ⟨fun x => v.1 (g⁻¹ * x), by
        change ∑ x : G, v.1 (g⁻¹ * x) = 0
        exact (Equiv.sum_comp (Equiv.mulLeft g⁻¹) v.1).trans v.2⟩
      map_add' := fun u v => by ext x; rfl
      map_smul' := fun r v => by ext x; rfl }
  map_one' := by ext v x; simp
  map_mul' g h := by ext v x; simp [mul_assoc]

private abbrev Q := IG →ₗ[ℤ] ℤ
private abbrev M := ℤ × Q

private def rhoM : Representation ℤ G M where
  toFun g :=
    { toFun := fun p => (p.1, rhoI.dual g p.2)
      map_add' := fun p q => by ext <;> simp
      map_smul' := fun r p => by ext <;> simp }
  map_one' := by
    apply LinearMap.ext; intro p; apply Prod.ext
    · rfl
    · change rhoI.dual 1 p.2 = p.2
      rw [map_one]
      rfl
  map_mul' g h := by
    apply LinearMap.ext; intro p; apply Prod.ext
    · rfl
    · simp [map_mul]

private def deltaSub (x : G) : IG :=
  ⟨fun y => (if y = x then 1 else 0) - (if y = 1 then 1 else 0), by
    change ∑ y : G, ((if y = x then (1 : ℤ) else 0) - (if y = 1 then 1 else 0)) = 0
    simp [Finset.sum_sub_distrib]⟩

private def evalI (x : G) : Q where
  toFun v := v.1 x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma sum_evalI : ∑ x : G, evalI x = 0 := by
  ext v
  change ∑ x : G, v.1 x = 0
  exact v.2

private lemma IG_eq_sum_deltaSub (v : IG) :
    v = ∑ x : G, v.1 x • deltaSub x := by
  ext y
  have hsum : ∑ x : G, v.1 x * (if y = x then (1 : ℤ) else 0) = v.1 y := by
    simp [Finset.sum_ite_eq]
  have hsum1 : ∑ x : G, v.1 x * (if y = 1 then (1 : ℤ) else 0) = 0 := by
    rw [← Finset.sum_mul, v.2, zero_mul]
  change v.1 y = (∑ x : G, v.1 x • deltaSub x : IG).1 y
  rw [Submodule.coe_sum, Finset.sum_apply]
  have : ∀ x : G, (v.1 x • deltaSub x).1 y =
      v.1 x * (if y = x then (1 : ℤ) else 0) - v.1 x * (if y = 1 then (1 : ℤ) else 0) := by
    intro x
    change v.1 x * ((if y = x then (1 : ℤ) else 0) - (if y = 1 then (1 : ℤ) else 0)) = _
    ring
  simp_rw [this, Finset.sum_sub_distrib, hsum, hsum1, sub_zero]

private lemma Q_eq_sum_evalI (φ : Q) :
    φ = ∑ x : G, φ (deltaSub x) • evalI x := by
  ext v
  conv_lhs => rw [IG_eq_sum_deltaSub v]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun x _ => mul_comm _ _

private lemma rhoI_dual_evalI (g x : G) : rhoI.dual g (evalI x) = evalI (g * x) := by
  ext v
  change v.1 (g⁻¹⁻¹ * x) = v.1 (g * x)
  simp

private def mkMA (f : G → ℤ) : MonoidAlgebra ℤ G :=
  ∑ x : G, MonoidAlgebra.single x (f x)

private lemma mkMA_coeff (f : G → ℤ) (x : G) : (mkMA f).coeff x = f x := by
  simp [mkMA, Finsupp.single_apply]

private lemma MA_eq_mkMA (a : MonoidAlgebra ℤ G) : a = mkMA (fun x => a.coeff x) := by
  ext x
  rw [mkMA_coeff]

private def mkFree (uF uT : G → ℤ) : Bool →₀ MonoidAlgebra ℤ G :=
  Finsupp.single false (mkMA uF) + Finsupp.single true (mkMA uT)

private lemma mkFree_coeff_false (uF uT : G → ℤ) (x : G) :
    ((mkFree uF uT) false).coeff x = uF x := by
  simp [mkFree, mkMA_coeff]

private lemma mkFree_coeff_true (uF uT : G → ℤ) (x : G) :
    ((mkFree uF uT) true).coeff x = uT x := by
  simp [mkFree, mkMA_coeff]

private lemma free_eq_mkFree (u : Rep.free ℤ G Bool) :
    u = mkFree (fun x => (u false).coeff x) (fun x => (u true).coeff x) := by
  ext b x
  cases b
  · exact (mkFree_coeff_false _ _ x).symm
  · exact (mkFree_coeff_true _ _ x).symm

private lemma free_rho_mkFree (g : G) (uF uT : G → ℤ) :
    (Rep.free ℤ G Bool).ρ g (mkFree uF uT) =
      mkFree (fun x => uF (g⁻¹ * x)) (fun x => uT (g⁻¹ * x)) := by
  have h1 : ∀ (b : Bool) (f : G → ℤ),
      (Rep.free ℤ G Bool).ρ g (Finsupp.single b (mkMA f)) =
        Finsupp.single b (mkMA (fun x => f (g⁻¹ * x))) := by
    intro b f
    change Representation.free ℤ G Bool g (Finsupp.single b (∑ x : G, MonoidAlgebra.single x (f x))) = _
    rw [Finsupp.single_finsetSum, map_sum]
    simp_rw [Representation.free_single_single]
    rw [← Finsupp.single_finsetSum]
    congr 1
    exact (Equiv.sum_comp (Equiv.mulLeft g⁻¹) (fun x => MonoidAlgebra.single (g * x) (f x))).symm.trans
      (Finset.sum_congr rfl fun x _ => by simp)
  change (Rep.free ℤ G Bool).ρ g (Finsupp.single false (mkMA uF) + Finsupp.single true (mkMA uT)) = _
  rw [map_add, h1, h1]
  rfl

private lemma free_rho_coeff (g : G) (u : Rep.free ℤ G Bool) (b : Bool) (x : G) :
    ((((Rep.free ℤ G Bool).ρ g u) b) : MonoidAlgebra ℤ G).coeff x = (u b).coeff (g⁻¹ * x) := by
  conv_lhs => rw [free_eq_mkFree u, free_rho_mkFree]
  cases b
  · rw [mkFree_coeff_false]
  · rw [mkFree_coeff_true]

/-- `f : M' ⟶ F` in the short exact sequence `0 → M' → F → M → 0`. -/
private def fMap : Rep.of rhoM.dual ⟶ Rep.free ℤ G Bool :=
  Rep.ofHom
    { toFun := fun ψ => mkFree (fun _ => ψ (1, 0)) (fun x => ψ (0, evalI x))
      map_add' := fun ψ₁ ψ₂ => by
        ext b x
        change ((mkFree _ _ b) : MonoidAlgebra ℤ G).coeff x =
          ((mkFree _ _ b) : MonoidAlgebra ℤ G).coeff x + ((mkFree _ _ b) : MonoidAlgebra ℤ G).coeff x
        cases b
        · simp [mkFree_coeff_false]
        · simp [mkFree_coeff_true]
      map_smul' := fun r ψ => by
        ext b x
        change ((mkFree _ _ b) : MonoidAlgebra ℤ G).coeff x =
          r * ((mkFree _ _ b) : MonoidAlgebra ℤ G).coeff x
        cases b
        · simp [mkFree_coeff_false]
        · simp [mkFree_coeff_true]
      isIntertwining' := fun g => LinearMap.ext fun ψ => by
        ext b x
        change (((mkFree (fun _ => (rhoM.dual g ψ) (1, 0))
          (fun y => (rhoM.dual g ψ) (0, evalI y))) b) : MonoidAlgebra ℤ G).coeff x =
          ((((Rep.free ℤ G Bool).ρ g (mkFree (fun _ => ψ (1, 0))
            (fun y => ψ (0, evalI y)))) b) : MonoidAlgebra ℤ G).coeff x
        rw [free_rho_coeff]
        cases b
        · rw [mkFree_coeff_false, mkFree_coeff_false]
          rfl
        · rw [mkFree_coeff_true, mkFree_coeff_true]
          change ψ (0, rhoI.dual g⁻¹ (evalI x)) = ψ (0, evalI (g⁻¹ * x))
          rw [rhoI_dual_evalI] }

/-- `g : F ⟶ M` in the short exact sequence `0 → M' → F → M → 0`. -/
private def gMap : Rep.free ℤ G Bool ⟶ Rep.of rhoM :=
  Rep.ofHom
    { toFun := fun u =>
        (∑ x : G, (u true).coeff x,
         { toFun := fun v => ∑ x : G, (u false).coeff x * v.1 x
           map_add' := fun v₁ v₂ => by
             simp only [Submodule.coe_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]
           map_smul' := fun r v => by
             simp only [SetLike.val_smul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, RingHom.id_apply]
             refine Finset.sum_congr rfl fun x _ => by ring })
      map_add' := fun u₁ u₂ => by
        ext
        · simp [Finset.sum_add_distrib]
        · simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun r u => by
        apply Prod.ext
        · change ∑ x : G, (r • u true).coeff x = r * ∑ x : G, (u true).coeff x
          simp only [MonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul, Finset.mul_sum]
        · ext v
          change ∑ x : G, (r • u false).coeff x * v.1 x = r * ∑ x : G, (u false).coeff x * v.1 x
          simp only [MonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ => by ring
      isIntertwining' := fun g => LinearMap.ext fun u => by
        apply Prod.ext
        · change ∑ x : G, (((Rep.free ℤ G Bool).ρ g u) true).coeff x = ∑ x : G, (u true).coeff x
          rw [Finset.sum_congr rfl fun x _ => free_rho_coeff g u true x]
          exact Equiv.sum_comp (Equiv.mulLeft g⁻¹) (fun x => (u true).coeff x)
        · ext v
          change ∑ x : G, (((Rep.free ℤ G Bool).ρ g u) false).coeff x * v.1 x =
            ∑ x : G, (u false).coeff x * v.1 (g⁻¹⁻¹ * x)
          rw [Finset.sum_congr rfl fun x _ => by rw [free_rho_coeff g u false x]]
          exact (Finset.sum_congr rfl fun x _ => by simp).trans
            (Equiv.sum_comp (Equiv.mulLeft g⁻¹) (fun x => (u false).coeff x * v.1 (g⁻¹⁻¹ * x))) }

private lemma f_comp_g : fMap ≫ gMap = 0 := by
  refine Rep.hom_ext (Representation.IntertwiningMap.ext (LinearMap.ext fun ψ =>
    Prod.ext ?_ (LinearMap.ext fun v => ?_)))
  · change ∑ x : G, ((mkFree (fun _ => ψ (1, 0)) (fun y => ψ (0, evalI y))) true).coeff x = 0
    simp_rw [mkFree_coeff_true]
    have h0 : ∑ x : G, ψ (0, evalI x) = ψ (0, ∑ x : G, evalI x) := by
      rw [← map_sum]
      exact congr_arg ψ (Prod.ext (by simp [Prod.fst_sum]) (by simp [Prod.snd_sum]))
    rw [h0, sum_evalI]
    exact map_zero ψ
  · change ∑ x : G, ((mkFree (fun _ => ψ (1, 0)) (fun y => ψ (0, evalI y))) false).coeff x * v.1 x = 0
    simp_rw [mkFree_coeff_false]
    rw [← Finset.mul_sum, v.2, mul_zero]

private lemma fMap_injective : Function.Injective fMap.hom := by
  intro ψ₁ ψ₂ h
  have h1 : ψ₁ (1, 0) = ψ₂ (1, 0) := by
    have := congr_arg (fun u : Rep.free ℤ G Bool => (u false).coeff 1) h
    simpa [fMap, mkFree_coeff_false] using this
  have h2 : ∀ x : G, ψ₁ (0, evalI x) = ψ₂ (0, evalI x) := by
    intro x
    have := congr_arg (fun u : Rep.free ℤ G Bool => (u true).coeff x) h
    simpa [fMap, mkFree_coeff_true] using this
  apply LinearMap.ext
  rintro ⟨z, φ⟩
  have hsplit : (z, φ) = z • ((1 : ℤ), (0 : Q)) + (0, φ) := by apply Prod.ext <;> simp
  rw [hsplit, map_add, map_add, map_smul, map_smul, h1]
  congr 1
  rw [Q_eq_sum_evalI φ]
  have hsum : ((0 : ℤ), ∑ x : G, φ (deltaSub x) • evalI x) =
      ∑ x : G, φ (deltaSub x) • ((0 : ℤ), evalI x) := by
    apply Prod.ext <;> simp [Prod.fst_sum, Prod.snd_sum]
  rw [hsum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [map_smul, map_smul, h2 x]

private lemma gMap_surjective : Function.Surjective gMap.hom := by
  rintro ⟨z, φ⟩
  refine ⟨mkFree (fun x => φ (deltaSub x)) (fun x => if x = 1 then z else 0), ?_⟩
  apply Prod.ext
  · change ∑ x : G, (mkFree _ _ true).coeff x = z
    simp [mkFree_coeff_true]
  · ext v
    change ∑ x : G, (mkFree _ _ false).coeff x * v.1 x = φ v
    simp only [mkFree_coeff_false]
    conv_rhs => rw [Q_eq_sum_evalI φ]
    simp [evalI]

private def sesLift {V : Type} [AddCommGroup V] (ρ : Representation ℤ G V)
    (k : Rep.of ρ ⟶ Rep.free ℤ G Bool) (hk : k ≫ gMap = 0) :
    Rep.of ρ ⟶ Rep.of rhoM.dual :=
  let hk0 : ∀ w : V, gMap.hom (k.hom w) = 0 := fun w => congr_arg (fun h => h.hom w) hk
  let toF : V → Rep.of rhoM.dual := fun w =>
    { toFun := fun p => p.1 * ((k.hom w) false).coeff 1 +
        p.2 ⟨fun x => ((k.hom w) true).coeff x, by
          change ∑ x : G, ((k.hom w) true).coeff x = 0
          have := congr_arg Prod.fst (hk0 w)
          simpa [gMap] using this⟩
      map_add' := fun p q => by simp; ring
      map_smul' := fun r p => by simp; ring }
  have hadd_toF : ∀ w₁ w₂ : V, toF (w₁ + w₂) = toF w₁ + toF w₂ := fun w₁ w₂ => by
    apply LinearMap.ext; rintro ⟨z, φ⟩
    have hadd : (⟨fun x => ((k.hom (w₁ + w₂)) true).coeff x, by
        change ∑ x : G, ((k.hom (w₁ + w₂)) true).coeff x = 0
        have := congr_arg Prod.fst (hk0 (w₁ + w₂))
        simpa [gMap] using this⟩ : IG) =
        ⟨fun x => ((k.hom w₁) true).coeff x, by
          change ∑ x : G, ((k.hom w₁) true).coeff x = 0
          have := congr_arg Prod.fst (hk0 w₁)
          simpa [gMap] using this⟩ +
        ⟨fun x => ((k.hom w₂) true).coeff x, by
          change ∑ x : G, ((k.hom w₂) true).coeff x = 0
          have := congr_arg Prod.fst (hk0 w₂)
          simpa [gMap] using this⟩ := by
      ext x; simp [map_add]
    change z * ((k.hom (w₁ + w₂)) false).coeff 1 + φ _ =
      (z * ((k.hom w₁) false).coeff 1 + φ _) + (z * ((k.hom w₂) false).coeff 1 + φ _)
    rw [hadd, map_add, map_add, Finsupp.add_apply, MonoidAlgebra.coeff_add, Finsupp.add_apply]
    ring
  let haddH : V →+ Rep.of rhoM.dual :=
    { toFun := toF
      map_zero' := by have := hadd_toF 0 0; simp at this; exact this
      map_add' := hadd_toF }
  Rep.ofHom
    { toFun := toF
      map_add' := hadd_toF
      map_smul' := fun r w => by simpa [haddH] using map_zsmul haddH r w
      isIntertwining' := fun g => LinearMap.ext fun w => by
        apply LinearMap.ext; rintro ⟨z, φ⟩
        have hkw : k.hom (ρ g w) = (Rep.free ℤ G Bool).ρ g (k.hom w) :=
          Rep.hom_comm_apply k g w
        have hF_const : ∀ x : G, ((k.hom w) false).coeff x = ((k.hom w) false).coeff 1 := by
          intro x
          have hx := congr_arg (fun p : M => p.2 (deltaSub x)) (hk0 w)
          change ∑ y : G, ((k.hom w) false).coeff y * (deltaSub x).1 y = 0 at hx
          simp [deltaSub, mul_sub, Finset.sum_sub_distrib] at hx
          linarith
        have hF1 : ((k.hom (ρ g w)) false).coeff 1 = ((k.hom w) false).coeff 1 := by
          rw [hkw, free_rho_coeff, hF_const]
        have hT : (⟨fun x => ((k.hom (ρ g w)) true).coeff x, by
            change ∑ x : G, ((k.hom (ρ g w)) true).coeff x = 0
            have := congr_arg Prod.fst (hk0 (ρ g w))
            simpa [gMap] using this⟩ : IG) =
            rhoI g ⟨fun x => ((k.hom w) true).coeff x, by
              change ∑ x : G, ((k.hom w) true).coeff x = 0
              have := congr_arg Prod.fst (hk0 w)
              simpa [gMap] using this⟩ := by
          ext x
          change ((k.hom (ρ g w)) true).coeff x = ((k.hom w) true).coeff (g⁻¹ * x)
          rw [hkw, free_rho_coeff]
        change z * ((k.hom (ρ g w)) false).coeff 1 + φ _ =
          z * ((k.hom w) false).coeff 1 + (rhoI.dual g⁻¹ φ) _
        rw [hF1, hT]
        congr 1
        change φ (rhoI g _) = φ (rhoI g⁻¹⁻¹ _)
        rw [inv_inv] }

private lemma sesLift_comp {V : Type} [AddCommGroup V] (ρ : Representation ℤ G V)
    (k : Rep.of ρ ⟶ Rep.free ℤ G Bool) (hk : k ≫ gMap = 0) :
    sesLift ρ k hk ≫ fMap = k := by
  refine Rep.hom_ext (Representation.IntertwiningMap.ext (LinearMap.ext fun w => ?_))
  have hk0 : gMap.hom (k.hom w) = 0 := congr_arg (fun h => h.hom w) hk
  have hF_const : ∀ x : G, ((k.hom w) false).coeff x = ((k.hom w) false).coeff 1 := by
    intro x
    have hx := congr_arg (fun p : M => p.2 (deltaSub x)) hk0
    change ∑ y : G, ((k.hom w) false).coeff y * (deltaSub x).1 y = 0 at hx
    simp [deltaSub, mul_sub, Finset.sum_sub_distrib] at hx
    linarith
  ext b x
  cases b
  · change ((mkFree _ _ false) : MonoidAlgebra ℤ G).coeff x = ((k.hom w) false).coeff x
    rw [mkFree_coeff_false]
    change (1 : ℤ) * ((k.hom w) false).coeff 1 + (0 : Q) _ = ((k.hom w) false).coeff x
    simp [hF_const x]
  · change ((mkFree _ _ true) : MonoidAlgebra ℤ G).coeff x = ((k.hom w) true).coeff x
    rw [mkFree_coeff_true]
    change (0 : ℤ) * ((k.hom w) false).coeff 1 + evalI x _ = ((k.hom w) true).coeff x
    simp [evalI]

private lemma ses_exact :
    (ShortComplex.mk fMap gMap f_comp_g).ShortExact := by
  have hmono : Mono fMap := (Rep.mono_iff_injective fMap).mpr fMap_injective
  have hepi : Epi gMap := (Rep.epi_iff_surjective gMap).mpr gMap_surjective
  have hker : Limits.IsLimit (Limits.KernelFork.ofι fMap f_comp_g) := by
    refine Limits.KernelFork.IsLimit.ofι _ _ (fun {W} k hk => ?_) (fun {W} k hk => ?_) (fun {W} k hk m hm => ?_)
    · rcases W with @⟨V, hV1, hV2, ρ⟩
      obtain rfl : hV2 = AddCommGroup.toIntModule V := Subsingleton.elim _ _
      exact sesLift ρ k hk
    · rcases W with @⟨V, hV1, hV2, ρ⟩
      obtain rfl : hV2 = AddCommGroup.toIntModule V := Subsingleton.elim _ _
      exact sesLift_comp ρ k hk
    · rw [← cancel_mono fMap]
      rcases W with @⟨V, hV1, hV2, ρ⟩
      obtain rfl : hV2 = AddCommGroup.toIntModule V := Subsingleton.elim _ _
      exact hm.trans (sesLift_comp ρ k hk).symm
  exact
    { exact := (ShortComplex.mk fMap gMap f_comp_g).exact_of_f_is_kernel hker
      mono_f := hmono
      epi_g := hepi }

/-- The trivial `ℤ[G]`-module `ℤ`. -/
private abbrev ZTriv : Rep ℤ G := Rep.trivial ℤ G ℤ

/-- The dual augmentation ideal `Q = Hom_ℤ(I_G, ℤ)` as a `Rep ℤ G`. -/
private abbrev QRep : Rep ℤ G := Rep.of rhoI.dual

/-- Single-generator free `ℤ[G]`-module `ℤ[G]`. -/
private abbrev FG : Rep ℤ G := Rep.free ℤ G Unit

private def freeUnitToFun (u : FG) (x : G) : ℤ := (u ()).coeff x

private def funToFreeUnit (f : G → ℤ) : Unit →₀ MonoidAlgebra ℤ G :=
  Finsupp.single () (mkMA f)

private lemma freeUnitToFun_funToFreeUnit (f : G → ℤ) (x : G) :
    freeUnitToFun (funToFreeUnit f) x = f x := by
  simp [freeUnitToFun, funToFreeUnit, mkMA_coeff]

private lemma funToFreeUnit_freeUnitToFun (u : FG) :
    funToFreeUnit (freeUnitToFun u) = u := by
  refine Finsupp.ext fun _ => MonoidAlgebra.ext (Finsupp.ext fun x => ?_)
  exact freeUnitToFun_funToFreeUnit (freeUnitToFun u) x

private lemma FG_rho_apply (g : G) (u : FG) (x : G) :
    freeUnitToFun (FG.ρ g u) x = freeUnitToFun u (g⁻¹ * x) := by
  have h1 : ∀ f : G → ℤ,
      FG.ρ g (funToFreeUnit f) = funToFreeUnit (fun y => f (g⁻¹ * y)) := by
    intro f
    change Representation.free ℤ G Unit g (Finsupp.single () (∑ y : G, MonoidAlgebra.single y (f y))) = _
    rw [Finsupp.single_finsetSum, map_sum]
    simp_rw [Representation.free_single_single]
    rw [← Finsupp.single_finsetSum]
    congr 1
    exact (Equiv.sum_comp (Equiv.mulLeft g⁻¹) (fun y => MonoidAlgebra.single (g * y) (f y))).symm.trans
      (Finset.sum_congr rfl fun y _ => by simp)
  conv_lhs => rw [← funToFreeUnit_freeUnitToFun u, h1]
  rw [freeUnitToFun_funToFreeUnit]

/-- Short exact sequence `0 → ℤ → ℤ[G] → Q → 0`. -/
private def iZ : ZTriv ⟶ FG :=
  Rep.ofHom
    { toFun := fun z => funToFreeUnit (fun _ => z)
      map_add' := fun a b => by
        refine Finsupp.ext fun _ => MonoidAlgebra.ext (Finsupp.ext fun x => ?_)
        change freeUnitToFun (funToFreeUnit (fun _ => a + b)) x =
          freeUnitToFun (funToFreeUnit (fun _ => a)) x + freeUnitToFun (funToFreeUnit (fun _ => b)) x
        simp [freeUnitToFun_funToFreeUnit]
      map_smul' := fun r a => by
        refine Finsupp.ext fun _ => MonoidAlgebra.ext (Finsupp.ext fun x => ?_)
        change freeUnitToFun (funToFreeUnit (fun _ => r * a)) x =
          r * freeUnitToFun (funToFreeUnit (fun _ => a)) x
        simp [freeUnitToFun_funToFreeUnit]
      isIntertwining' := fun g => LinearMap.ext fun a => by
        refine Finsupp.ext fun _ => MonoidAlgebra.ext (Finsupp.ext fun x => ?_)
        change freeUnitToFun (funToFreeUnit (fun _ => a)) x =
          freeUnitToFun (FG.ρ g (funToFreeUnit (fun _ => a))) x
        rw [FG_rho_apply, freeUnitToFun_funToFreeUnit, freeUnitToFun_funToFreeUnit] }

private def pQ : FG ⟶ QRep :=
  Rep.ofHom
    { toFun := fun u =>
        { toFun := fun v => ∑ x : G, freeUnitToFun u x * v.1 x
          map_add' := fun v₁ v₂ => by simp [mul_add, Finset.sum_add_distrib]
          map_smul' := fun r v => by
            simp only [SetLike.val_smul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, RingHom.id_apply]
            refine Finset.sum_congr rfl fun x _ => by ring }
      map_add' := fun u₁ u₂ => by ext v; simp [freeUnitToFun, add_mul, Finset.sum_add_distrib]
      map_smul' := fun r u => by
        ext v
        change ∑ x : G, (r • u ()).coeff x * v.1 x = r * ∑ x : G, (u ()).coeff x * v.1 x
        simp only [MonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => by ring
      isIntertwining' := fun g => LinearMap.ext fun u => by
        ext v
        change ∑ x : G, freeUnitToFun (FG.ρ g u) x * v.1 x =
          ∑ x : G, freeUnitToFun u x * v.1 (g⁻¹⁻¹ * x)
        rw [Finset.sum_congr rfl fun x _ => by rw [FG_rho_apply g u x]]
        exact (Finset.sum_congr rfl fun x _ => by simp).trans
          (Equiv.sum_comp (Equiv.mulLeft g⁻¹) (fun x => freeUnitToFun u x * v.1 (g⁻¹⁻¹ * x))) }

private lemma iZ_comp_pQ : iZ ≫ pQ = 0 := by
  refine Rep.hom_ext (Representation.IntertwiningMap.ext (LinearMap.ext fun z =>
    LinearMap.ext fun v => ?_))
  change ∑ x : G, freeUnitToFun (funToFreeUnit (fun _ => z)) x * v.1 x = 0
  simp_rw [freeUnitToFun_funToFreeUnit]
  rw [← Finset.mul_sum, v.2, mul_zero]

private lemma sesZQ_exact :
    (ShortComplex.mk iZ pQ iZ_comp_pQ).ShortExact := by
  have hmono : Mono iZ := (Rep.mono_iff_injective iZ).mpr fun a b h => by
    have := congr_arg (fun u : FG => freeUnitToFun u 1) h
    simpa [iZ, freeUnitToFun_funToFreeUnit] using this
  have hepi : Epi pQ := (Rep.epi_iff_surjective pQ).mpr fun φ => by
    refine ⟨funToFreeUnit (fun x => φ (deltaSub x)), ?_⟩
    ext v
    change ∑ x : G, freeUnitToFun (funToFreeUnit (fun y => φ (deltaSub y))) x * v.1 x = φ v
    simp_rw [freeUnitToFun_funToFreeUnit]
    conv_rhs => rw [Q_eq_sum_evalI φ]
    simp [evalI]
  have hker : Limits.IsLimit (Limits.KernelFork.ofι iZ iZ_comp_pQ) := by
    refine Limits.KernelFork.IsLimit.ofι _ _ (fun {W} k hk => ?_) (fun {W} k hk => ?_) (fun {W} k hk m hm => ?_)
    · rcases W with @⟨V, hV1, hV2, ρ⟩
      obtain rfl : hV2 = AddCommGroup.toIntModule V := Subsingleton.elim _ _
      let haddH : V →+ ZTriv :=
        { toFun := fun w => freeUnitToFun (k.hom w) 1
          map_zero' := by simp [freeUnitToFun]
          map_add' := fun w₁ w₂ => by simp [freeUnitToFun, map_add] }
      exact Rep.ofHom
        { toFun := haddH
          map_add' := haddH.map_add'
          map_smul' := fun r w => map_zsmul haddH r w
          isIntertwining' := fun g => LinearMap.ext fun w => by
            have hk0 : pQ.hom (k.hom w) = 0 := congr_arg (fun h => h.hom w) hk
            have hconst : ∀ x : G, freeUnitToFun (k.hom w) x = freeUnitToFun (k.hom w) 1 := by
              intro x
              have hx := congr_arg (fun φ : Q => φ (deltaSub x)) hk0
              change ∑ y : G, freeUnitToFun (k.hom w) y * (deltaSub x).1 y = 0 at hx
              simp [deltaSub, mul_sub, Finset.sum_sub_distrib, Finset.sum_ite_eq] at hx
              linarith
            change freeUnitToFun (k.hom (ρ g w)) 1 = freeUnitToFun (k.hom w) 1
            rw [Rep.hom_comm_apply k g w, FG_rho_apply, hconst] }
    · rcases W with @⟨V, hV1, hV2, ρ⟩
      obtain rfl : hV2 = AddCommGroup.toIntModule V := Subsingleton.elim _ _
      refine Rep.hom_ext (Representation.IntertwiningMap.ext (LinearMap.ext fun w => ?_))
      have hk0 : pQ.hom (k.hom w) = 0 := congr_arg (fun h => h.hom w) hk
      have hconst : ∀ x : G, freeUnitToFun (k.hom w) x = freeUnitToFun (k.hom w) 1 := by
        intro x
        have hx := congr_arg (fun φ : Q => φ (deltaSub x)) hk0
        change ∑ y : G, freeUnitToFun (k.hom w) y * (deltaSub x).1 y = 0 at hx
        simp [deltaSub, mul_sub, Finset.sum_sub_distrib, Finset.sum_ite_eq] at hx
        linarith
      refine Finsupp.ext fun _ => MonoidAlgebra.ext (Finsupp.ext fun x => ?_)
      change freeUnitToFun (funToFreeUnit (fun _ => freeUnitToFun (k.hom w) 1)) x =
        freeUnitToFun (k.hom w) x
      rw [freeUnitToFun_funToFreeUnit, hconst x]
    · rw [← cancel_mono iZ]
      rcases W with @⟨V, hV1, hV2, ρ⟩
      obtain rfl : hV2 = AddCommGroup.toIntModule V := Subsingleton.elim _ _
      refine hm.trans (Rep.hom_ext (Representation.IntertwiningMap.ext (LinearMap.ext fun w => ?_)))
      have hk0 : pQ.hom (k.hom w) = 0 := congr_arg (fun h => h.hom w) hk
      have hconst : ∀ x : G, freeUnitToFun (k.hom w) x = freeUnitToFun (k.hom w) 1 := by
        intro x
        have hx := congr_arg (fun φ : Q => φ (deltaSub x)) hk0
        change ∑ y : G, freeUnitToFun (k.hom w) y * (deltaSub x).1 y = 0 at hx
        simp [deltaSub, mul_sub, Finset.sum_sub_distrib, Finset.sum_ite_eq] at hx
        linarith
      refine Finsupp.ext fun _ => MonoidAlgebra.ext (Finsupp.ext fun x => ?_)
      change freeUnitToFun (k.hom w) x =
        freeUnitToFun (funToFreeUnit (fun _ => freeUnitToFun (k.hom w) 1)) x
      rw [freeUnitToFun_funToFreeUnit, hconst x]
  exact
    { exact := (ShortComplex.mk iZ pQ iZ_comp_pQ).exact_of_f_is_kernel hker
      mono_f := hmono
      epi_g := hepi }

/-- `H¹(G, ℤ[G]) = 0`. -/
private lemma H1_FG_subsingleton : Subsingleton (groupCohomology FG 1) := by
  refine ⟨fun a b => ?_⟩
  have hzero : ∀ x : groupCohomology FG 1, x = 0 := by
    intro x
    induction x using groupCohomology.H1_induction_on with
    | h c =>
      rw [groupCohomology.H1π_eq_zero_iff]
      refine ⟨funToFreeUnit (fun x => -freeUnitToFun (c x) x), ?_⟩
      refine funext fun g => Finsupp.ext fun _ => MonoidAlgebra.ext (Finsupp.ext fun x => ?_)
      change freeUnitToFun (FG.ρ g (funToFreeUnit (fun y => -freeUnitToFun (c y) y))) x -
        freeUnitToFun (funToFreeUnit (fun y => -freeUnitToFun (c y) y)) x =
        freeUnitToFun (c g) x
      rw [FG_rho_apply, freeUnitToFun_funToFreeUnit, freeUnitToFun_funToFreeUnit]
      have hc := (groupCohomology.mem_cocycles₁_iff (A := FG) c).mp c.2 g (g⁻¹ * x)
      have hcx := congr_arg (fun u : FG => freeUnitToFun u x) hc
      simp only [mul_inv_cancel_left] at hcx
      change freeUnitToFun (c x) x =
        freeUnitToFun (FG.ρ g (c (g⁻¹ * x))) x + freeUnitToFun (c g) x at hcx
      rw [FG_rho_apply] at hcx
      linarith
  rw [hzero a, hzero b]

/-- `Ĥ^0(G, ℤ[G]) = 0`. -/
private lemma tate0_FG_subsingleton : Subsingleton (tateCohomology FG 0) := by
  have hiso : (tateComplex FG).sc 0 ≅ (tateComplex FG).sc' (-1) 0 1 :=
    (tateComplex FG).isoSc' (-1) 0 1 (by simp) (by simp)
  suffices hEx : ((tateComplex FG).sc' (-1) 0 1).Exact by
    have hEx' : ((tateComplex FG).sc 0).Exact := ShortComplex.exact_of_iso hiso.symm hEx
    have hZ : Limits.IsZero (tateCohomology FG 0) :=
      (ShortComplex.exact_iff_isZero_homology ((tateComplex FG).sc 0)).mp hEx'
    refine ⟨fun a b => ?_⟩
    have hid : (𝟙 (tateCohomology FG 0)) = 0 := hZ.eq_of_src _ _
    have ha := congr_arg (fun f => f a) hid
    have hb := congr_arg (fun f => f b) hid
    exact ha.trans hb.symm
  rw [ShortComplex.moduleCat_exact_iff]
  intro z hz
  change (inhomogeneousCochains FG).d 0 1 z = 0 at hz
  have hinv : ∀ g : G, FG.ρ g ((cochainsIso₀ FG).hom z) = (cochainsIso₀ FG).hom z := by
    intro g
    have h0 : (d₀₁ FG) ((cochainsIso₀ FG).hom z) = 0 := by
      have hcomp := congr_arg (fun f => f z) (comp_d₀₁_eq FG)
      have h1 : (cochainsIso₁ FG).hom ((inhomogeneousCochains FG).d 0 1 z) =
          (d₀₁ FG) ((cochainsIso₀ FG).hom z) := hcomp.symm
      rw [hz, map_zero] at h1
      exact h1.symm
    have hg := congr_fun h0 g
    simpa [d₀₁] using sub_eq_zero.mp hg
  let u : FG := (cochainsIso₀ FG).hom z
  have hconst : ∀ x : G, freeUnitToFun u x = freeUnitToFun u 1 := by
    intro x
    have := congr_arg (fun w : FG => freeUnitToFun w 1) (hinv x⁻¹)
    rw [FG_rho_apply] at this
    simpa [G_inv_eq] using this
  let w : FG := funToFreeUnit (fun x => if x = 1 then freeUnitToFun u 1 else 0)
  refine ⟨(groupHomology.chainsIso₀ FG).inv w, ?_⟩
  change FG.tateNorm ((groupHomology.chainsIso₀ FG).inv w) = z
  apply (ModuleCat.mono_iff_injective (cochainsIso₀ FG).hom).mp inferInstance
  have ht : (cochainsIso₀ FG).hom (FG.tateNorm ((groupHomology.chainsIso₀ FG).inv w)) =
      FG.ρ.norm w := by
    simp [Rep.tateNorm]
    rfl
  rw [ht]
  change FG.ρ.norm w = u
  rw [← funToFreeUnit_freeUnitToFun u]
  refine Finsupp.ext fun _ => MonoidAlgebra.ext (Finsupp.ext fun x => ?_)
  change ∑ g : G, freeUnitToFun (FG.ρ g w) x = freeUnitToFun (funToFreeUnit (freeUnitToFun u)) x
  rw [Finset.sum_congr rfl fun g _ => FG_rho_apply g w x, freeUnitToFun_funToFreeUnit]
  simp only [w, freeUnitToFun_funToFreeUnit]
  have : ∑ g : G, (if g⁻¹ * x = 1 then freeUnitToFun u 1 else 0) = freeUnitToFun u 1 := by
    rw [Finset.sum_eq_single x]
    · simp
    · intro g _ hgx
      have : g⁻¹ * x ≠ 1 := by
        intro h
        apply hgx
        have := congr_arg (g * ·) h
        simpa using this.symm
      simp [this]
    · intro hx; exact absurd (Finset.mem_univ x) hx
  rw [this, hconst x]

/-- `H¹(G, ℤ) = 0`. -/
private lemma H1_ZTriv_subsingleton : Subsingleton (groupCohomology ZTriv 1) := by
  refine ⟨fun a b => ?_⟩
  have hzero : ∀ x : groupCohomology ZTriv 1, x = 0 := by
    intro x
    induction x using groupCohomology.H1_induction_on with
    | h c =>
      rw [groupCohomology.H1π_eq_zero_iff]
      refine ⟨0, ?_⟩
      ext g
      have h1 := (groupCohomology.mem_cocycles₁_iff (A := ZTriv) c).mp c.2 1 1
      have h2 := (groupCohomology.mem_cocycles₁_iff (A := ZTriv) c).mp c.2 g g
      simp only [mul_one, G_mul_self] at h1 h2
      change (0 : ℤ) - 0 = c g
      change c 1 = c 1 + c 1 at h1
      change c 1 = c g + c g at h2
      linarith
  rw [hzero a, hzero b]

/-- Every element of `H²(G, ℤ)` is 2-torsion: `x + x = 0`. -/
private lemma H2_ZTriv_two_torsion (x : groupCohomology ZTriv 2) : x + x = 0 := by
  induction x using groupCohomology.H2_induction_on with
  | h c =>
    rw [← map_add, groupCohomology.H2π_eq_zero_iff]
    refine ⟨fun g => c (g, g) + c (1, 1), ?_⟩
    ext ⟨a, b⟩
    change (c (b, b) + c (1, 1)) - (c (a * b, a * b) + c (1, 1)) + (c (a, a) + c (1, 1)) =
      c (a, b) + c (a, b)
    have hc : ∀ x y z : G, c (y, z) - c (x * y, z) + c (x, y * z) - c (x, y) = 0 := by
      intro x y z
      exact (groupCohomology.mem_cocycles₂_def (A := ZTriv) c).mp c.2 x y z
    have h1 := hc a a b
    have h2 := hc a b b
    have h3 := hc a b (a * b)
    have h4 := hc (a * b) a b
    have h5 := hc 1 1 b
    have h6 := hc a 1 1
    have h7 := hc b (a * b) a
    have h8 := hc (a * b) b a
    have h9 := hc b a b
    have h10 := hc a (a * b) b
    have h11 := hc b a a
    have h12 := hc b b a
    have haa : a * a = 1 := G_mul_self a
    have hbb : b * b = 1 := G_mul_self b
    have hab : b * a = a * b := mul_comm b a
    have hab_a : (a * b) * a = b := by rw [← hab, mul_assoc, haa, mul_one]
    have hab_b : (a * b) * b = a := by rw [mul_assoc, hbb, mul_one]
    have ha_ab : a * (a * b) = b := by rw [← mul_assoc, haa, one_mul]
    have hb_ab : b * (a * b) = a := by rw [← hab, ← mul_assoc, hbb, one_mul]
    simp only [haa, hbb, hab, hab_a, hab_b, ha_ab, hb_ab, one_mul, mul_one] at h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
    linarith

/-- `Ĥ^0(G, ℤ)` has an element `x` with `x + x ≠ 0` (since `Ĥ^0(G, ℤ) ≅ ℤ/4ℤ`). -/
private lemma tate0_ZTriv_exists_two_ne_zero :
    ∃ x : tateCohomology ZTriv 0, x + x ≠ 0 := by
  let sc' := (tateComplex ZTriv).sc' (-1) 0 1
  have hiso : (tateComplex ZTriv).sc 0 ≅ sc' :=
    (tateComplex ZTriv).isoSc' (-1) 0 1 (by simp) (by simp)
  let z0 : sc'.X₂ := (cochainsIso₀ ZTriv).inv (1 : ℤ)
  have hz0_cycle : sc'.g z0 = 0 := by
    change (inhomogeneousCochains ZTriv).d 0 1 ((cochainsIso₀ ZTriv).inv (1 : ℤ)) = 0
    have hd : d₀₁ ZTriv (1 : ℤ) = 0 := by
      ext g
      change (1 : ℤ) - 1 = 0
      ring
    have hcomp := congr_arg (fun f => f ((cochainsIso₀ ZTriv).inv (1 : ℤ))) (comp_d₀₁_eq ZTriv)
    have h1 : (cochainsIso₁ ZTriv).hom ((inhomogeneousCochains ZTriv).d 0 1 ((cochainsIso₀ ZTriv).inv (1 : ℤ))) =
        d₀₁ ZTriv ((cochainsIso₀ ZTriv).hom ((cochainsIso₀ ZTriv).inv (1 : ℤ))) := hcomp.symm
    rw [Iso.inv_hom_id_apply, hd] at h1
    exact (ModuleCat.mono_iff_injective (cochainsIso₁ ZTriv).hom).mp inferInstance (by simpa using h1)
  let c0 : sc'.cycles := sc'.cyclesMk z0 hz0_cycle
  let x' : sc'.homology := sc'.homologyπ c0
  let eH : tateCohomology ZTriv 0 ≅ sc'.homology := ShortComplex.homologyMapIso hiso
  refine ⟨eH.inv x', ?_⟩
  intro h2
  have h2' : sc'.homologyπ (c0 + c0) = 0 := by
    have := congr_arg eH.hom h2
    rw [map_add, map_zero, Iso.inv_hom_id_apply] at this
    rw [map_add]
    exact this
  have hex : (ShortComplex.mk sc'.toCycles sc'.homologyπ sc'.toCycles_comp_homologyπ).Exact :=
    ShortComplex.exact_of_g_is_cokernel _ (sc'.homologyIsCokernel)
  obtain ⟨y, hy⟩ := (ShortComplex.moduleCat_exact_iff _).mp hex (c0 + c0) h2'
  have hy' : sc'.f y = z0 + z0 := by
    have h1 := congr_arg sc'.iCycles hy
    have hti : sc'.iCycles (sc'.toCycles y) = sc'.f y :=
      congr_arg (fun f => f y) sc'.toCycles_i
    have hi : sc'.iCycles c0 = z0 := sc'.i_cyclesMk z0 hz0_cycle
    rw [hti, map_add, hi] at h1
    exact h1
  let y0 : (groupHomology.inhomogeneousChains ZTriv).X 0 := y
  have hval : (cochainsIso₀ ZTriv).hom (ZTriv.tateNorm y0) =
      (cochainsIso₀ ZTriv).hom ((cochainsIso₀ ZTriv).inv (1 : ℤ) + (cochainsIso₀ ZTriv).inv (1 : ℤ)) :=
    congr_arg (cochainsIso₀ ZTriv).hom hy'
  have ht : (cochainsIso₀ ZTriv).hom (ZTriv.tateNorm y0) =
      ZTriv.ρ.norm ((groupHomology.chainsIso₀ ZTriv).hom y0) := by
    simp [Rep.tateNorm]
    rfl
  rw [ht, map_add, Iso.inv_hom_id_apply] at hval
  have hnorm : ZTriv.ρ.norm ((groupHomology.chainsIso₀ ZTriv).hom y0) =
      4 * ((groupHomology.chainsIso₀ ZTriv).hom y0) := by
    change ∑ _g : G, ((groupHomology.chainsIso₀ ZTriv).hom y0 : ℤ) = _
    simp
  rw [hnorm] at hval
  have hval' : (4 : ℤ) * ((groupHomology.chainsIso₀ ZTriv).hom y0 : ℤ) = 1 + 1 := hval
  omega

/-- Every element of `tateCohomology (Rep.of rhoM) 1` satisfies `x + x = 0`. -/
private lemma tate1_M_two_torsion (x : tateCohomology (Rep.of rhoM) 1) : x + x = 0 := by
  let p1 : Rep.of rhoM ⟶ ZTriv :=
    Rep.ofHom
      { toFun := Prod.fst
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        isIntertwining' := fun _ => LinearMap.ext fun _ => rfl }
  let p2 : Rep.of rhoM ⟶ QRep :=
    Rep.ofHom
      { toFun := Prod.snd
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        isIntertwining' := fun _ => LinearMap.ext fun _ => rfl }
  let i1 : ZTriv ⟶ Rep.of rhoM :=
    Rep.ofHom
      { toFun := fun z => (z, 0)
        map_add' := fun _ _ => by ext <;> simp
        map_smul' := fun _ _ => by ext <;> simp
        isIntertwining' := fun _ => LinearMap.ext fun _ => by ext <;> simp [rhoM] }
  let i2 : QRep ⟶ Rep.of rhoM :=
    Rep.ofHom
      { toFun := fun q => (0, q)
        map_add' := fun _ _ => by ext <;> simp
        map_smul' := fun _ _ => by ext <;> simp
        isIntertwining' := fun _ => LinearMap.ext fun _ => by ext <;> simp [rhoM] }
  have hdecomp : p1 ≫ i1 + p2 ≫ i2 = 𝟙 (Rep.of rhoM) := by
    refine Rep.hom_ext (Representation.IntertwiningMap.ext (LinearMap.ext fun ⟨z, q⟩ =>
      Prod.ext ?_ ?_))
    · change z + 0 = z; simp
    · change 0 + q = q; simp
  have : (tateCohomologyFunctor (R := ℤ) (G := G) 1).Additive :=
    inferInstanceAs ((tateComplexFunctor ℤ G ⋙ HomologicalComplex.homologyFunctor _ _ 1).Additive)
  have hFdecomp :
      (tateCohomologyFunctor 1).map p1 ≫ (tateCohomologyFunctor 1).map i1 +
      (tateCohomologyFunctor 1).map p2 ≫ (tateCohomologyFunctor 1).map i2 =
      𝟙 (tateCohomology (Rep.of rhoM) 1) := by
    rw [← (tateCohomologyFunctor 1).map_comp, ← (tateCohomologyFunctor 1).map_comp,
      ← (tateCohomologyFunctor 1).map_add, hdecomp]
    exact (tateCohomologyFunctor 1).map_id (Rep.of rhoM)
  have hZ1 : ∀ y : tateCohomology ZTriv 1, y = 0 := by
    intro y
    have e := (TateCohomology.isoGroupCohomology (R := ℤ) (G := G) 1).app ZTriv
    exact (ModuleCat.mono_iff_injective e.hom).mp inferInstance
      (@Subsingleton.elim _ H1_ZTriv_subsingleton _ _)
  have hQ1 : ∀ y : tateCohomology QRep 1, y + y = 0 := by
    intro y
    have hδ : (TateCohomology.δ sesZQ_exact 1) (y + y) = 0 := by
      rw [map_add]
      have e2 := (TateCohomology.isoGroupCohomology (R := ℤ) (G := G) 2).app ZTriv
      apply (ModuleCat.mono_iff_injective e2.hom).mp inferInstance
      rw [map_add, map_zero]
      exact H2_ZTriv_two_torsion _
    have hex := TateCohomology.exact₃ sesZQ_exact 1
    obtain ⟨w, hw⟩ := (ShortComplex.moduleCat_exact_iff _).mp hex (y + y) hδ
    have hw0 : w = 0 := by
      have e1 := (TateCohomology.isoGroupCohomology (R := ℤ) (G := G) 1).app FG
      exact (ModuleCat.mono_iff_injective e1.hom).mp inferInstance
        (@Subsingleton.elim _ H1_FG_subsingleton _ _)
    rw [hw0, map_zero] at hw
    exact hw.symm
  have hx := congr_arg (fun f => f (x + x)) hFdecomp
  simp only [ModuleCat.hom_add, ModuleCat.hom_comp, ModuleCat.hom_id, LinearMap.add_apply,
    LinearMap.comp_apply, LinearMap.id_apply, map_add] at hx
  rw [hZ1 ((tateCohomologyFunctor 1).map p1 x), map_zero, zero_add] at hx
  rw [← map_add, hQ1 ((tateCohomologyFunctor 1).map p2 x), map_zero] at hx
  exact hx.symm

/-- `tateCohomology (Rep.of rhoM) (-1)` has an element `x` with `x + x ≠ 0`. -/
private lemma tateNeg1_M_exists_two_ne_zero :
    ∃ x : tateCohomology (Rep.of rhoM) (-1), x + x ≠ 0 := by
  let p2 : Rep.of rhoM ⟶ QRep :=
    Rep.ofHom
      { toFun := Prod.snd
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        isIntertwining' := fun _ => LinearMap.ext fun _ => rfl }
  let i2 : QRep ⟶ Rep.of rhoM :=
    Rep.ofHom
      { toFun := fun q => (0, q)
        map_add' := fun _ _ => by ext <;> simp
        map_smul' := fun _ _ => by ext <;> simp
        isIntertwining' := fun _ => LinearMap.ext fun _ => by ext <;> simp [rhoM] }
  have hi2p2 : i2 ≫ p2 = 𝟙 QRep := by
    ext q; rfl
  obtain ⟨z, hz⟩ := tate0_ZTriv_exists_two_ne_zero
  have hex := TateCohomology.exact₁ sesZQ_exact (-1)
  have hmap0 : (tateCohomologyFunctor 0).map iZ z = 0 :=
    @Subsingleton.elim _ tate0_FG_subsingleton _ _
  obtain ⟨q, hq⟩ := (ShortComplex.moduleCat_exact_iff _).mp hex z hmap0
  refine ⟨(tateCohomologyFunctor (-1)).map i2 q, ?_⟩
  intro h2
  have h2q : q + q = 0 := by
    have := congr_arg ((tateCohomologyFunctor (-1)).map p2) h2
    rw [map_add, map_zero] at this
    have hcomp : (tateCohomologyFunctor (-1)).map p2 ((tateCohomologyFunctor (-1)).map i2 q) = q := by
      have h : (tateCohomologyFunctor (-1)).map i2 ≫ (tateCohomologyFunctor (-1)).map p2 =
          𝟙 (tateCohomology QRep (-1)) := by
        rw [← (tateCohomologyFunctor (-1)).map_comp, hi2p2]
        exact (tateCohomologyFunctor (-1)).map_id QRep
      exact congr_arg (fun f => f q) h
    rw [hcomp] at this
    exact this
  have : z + z = 0 := by
    rw [← hq, ← map_add, h2q, map_zero]
  exact hz this

end

end Mo311053Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_311053.main) := by
  intro hmain
  obtain ⟨e⟩ := hmain Mo311053Proof.G Mo311053Proof.M Mo311053Proof.rhoM Bool
    Mo311053Proof.fMap Mo311053Proof.gMap Mo311053Proof.f_comp_g
    Mo311053Proof.ses_exact (-1)
  obtain ⟨x, hx⟩ := Mo311053Proof.tateNeg1_M_exists_two_ne_zero
  have h2 : e.inv x + e.inv x = 0 := Mo311053Proof.tate1_M_two_torsion (e.inv x)
  have h2x : x + x = 0 := by
    have := congr_arg e.hom h2
    rw [map_add, map_zero] at this
    simpa using this
  exact hx h2x
