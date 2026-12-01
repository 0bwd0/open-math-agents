import Mathlib

/-!
# Lifting paths along group quotients relative to a base
[Source](https://mathoverflow.net/questions/446351)
-/

namespace OMA.S_mo_446351

structure SGroup (S G : Type) [TopologicalSpace S] [TopologicalSpace G] where
  proj : G → S
  continuous_proj : Continuous proj
  one : S → G
  continuous_one : Continuous one
  proj_one : ∀ s : S, proj (one s) = s
  mul : { p : G × G // proj p.1 = proj p.2 } → G
  continuous_mul : Continuous mul
  proj_mul : ∀ p : { p : G × G // proj p.1 = proj p.2 }, proj (mul p) = proj p.1.1
  inv : G → G
  continuous_inv : Continuous inv
  proj_inv : ∀ g : G, proj (inv g) = proj g
  mul_assoc : ∀ (a b c : G) (hab : proj a = proj b) (hbc : proj b = proj c),
    mul ⟨(mul ⟨(a, b), hab⟩, c), (proj_mul ⟨(a, b), hab⟩).trans (hab.trans hbc)⟩ =
      mul ⟨(a, mul ⟨(b, c), hbc⟩), hab.trans (proj_mul ⟨(b, c), hbc⟩).symm⟩
  one_mul : ∀ g : G, mul ⟨(one (proj g), g), proj_one (proj g)⟩ = g
  mul_one : ∀ g : G, mul ⟨(g, one (proj g)), (proj_one (proj g)).symm⟩ = g
  inv_mul_cancel : ∀ g : G, mul ⟨(inv g, g), proj_inv g⟩ = one (proj g)

structure SAction {S G : Type} [TopologicalSpace S] [TopologicalSpace G]
    (GStr : SGroup S G) (X : Type) [TopologicalSpace X] (projX : X → S) where
  smul : { p : G × X // GStr.proj p.1 = projX p.2 } → X
  continuous_smul : Continuous smul
  proj_smul : ∀ p : { p : G × X // GStr.proj p.1 = projX p.2 }, projX (smul p) = projX p.1.2
  one_smul : ∀ x : X, smul ⟨(GStr.one (projX x), x), GStr.proj_one (projX x)⟩ = x
  mul_smul : ∀ (g h : G) (x : X) (hgh : GStr.proj g = GStr.proj h) (hx : GStr.proj h = projX x),
    smul ⟨(GStr.mul ⟨(g, h), hgh⟩, x), (GStr.proj_mul ⟨(g, h), hgh⟩).trans (hgh.trans hx)⟩ =
      smul ⟨(g, smul ⟨(h, x), hx⟩), hgh.trans (hx.trans (proj_smul ⟨(h, x), hx⟩).symm)⟩

def constSGroup (S Γ : Type) [TopologicalSpace S] [Group Γ] [TopologicalSpace Γ]
    [DiscreteTopology Γ] : SGroup S (S × Γ) where
  proj := Prod.fst
  continuous_proj := continuous_fst
  one s := (s, 1)
  continuous_one := continuous_id.prodMk continuous_const
  proj_one _ := rfl
  mul p := (p.1.1.1, p.1.1.2 * p.1.2.2)
  continuous_mul := (continuous_fst.comp (continuous_fst.comp continuous_subtype_val)).prodMk
    ((continuous_snd.comp (continuous_fst.comp continuous_subtype_val)).mul
      (continuous_snd.comp (continuous_snd.comp continuous_subtype_val)))
  proj_mul _ := rfl
  inv p := (p.1, p.2⁻¹)
  continuous_inv := continuous_fst.prodMk (continuous_inv.comp continuous_snd)
  proj_inv _ := rfl
  mul_assoc a b c hab _ := by ext <;> simp [hab, _root_.mul_assoc]
  one_mul g := by ext <;> simp
  mul_one g := by ext <;> simp
  inv_mul_cancel g := by ext <;> simp

def constSAction (S Γ X : Type) [TopologicalSpace S] [Group Γ] [TopologicalSpace Γ]
    [DiscreteTopology Γ] [TopologicalSpace X] [MulAction Γ X] [ContinuousConstSMul Γ X]
    (projX : X → S) (hproj : ∀ (γ : Γ) (x : X), projX (γ • x) = projX x) :
    SAction (constSGroup S Γ) X projX where
  smul p := p.1.1.2 • p.1.2
  continuous_smul :=
    ((continuous_prod_of_discrete_left (f := fun p : Γ × X => p.1 • p.2)).mpr
      (fun γ : Γ => continuous_const_smul γ)).comp
      ((continuous_snd.comp (continuous_fst.comp continuous_subtype_val)).prodMk
        (continuous_snd.comp continuous_subtype_val))
  proj_smul p := hproj p.1.1.2 p.1.2
  one_smul x := by simp [constSGroup]
  mul_smul g h x _ _ := by simp [constSGroup, mul_smul]

def IsSQuotient {S G : Type} [TopologicalSpace S] [TopologicalSpace G] (GStr : SGroup S G)
    {X : Type} [TopologicalSpace X] (projX : X → S) (act : SAction GStr X projX)
    (Q : Type) [TopologicalSpace Q] (q : X → Q) (projQ : Q → S) : Prop :=
  Continuous q ∧ Continuous projQ ∧ projQ ∘ q = projX ∧
  (∀ p : { p : G × X // GStr.proj p.1 = projX p.2 }, q (act.smul p) = q p.1.2) ∧
  (∀ (Y : Type) [TopologicalSpace Y] (projY : Y → S) (_ : Continuous projY)
    (f : X → Y) (_ : Continuous f) (_ : projY ∘ f = projX)
    (_ : ∀ p : { p : G × X // GStr.proj p.1 = projX p.2 }, f (act.smul p) = f p.1.2),
    ∃! fbar : Q → Y, Continuous fbar ∧ projY ∘ fbar = projQ ∧ fbar ∘ q = f)

theorem main :
    (∀ (S : Type) [TopologicalSpace S] (X : Type) [TopologicalSpace X]
      (projX : X → S) (hprojX : Continuous projX)
      (G : Type) [TopologicalSpace G] (GStr : SGroup S G) (act : SAction GStr X projX),
      ∃ (Q : Type) (_ : TopologicalSpace Q) (q : X → Q) (projQ : Q → S),
        IsSQuotient GStr projX act Q q projQ) ∧
    (∀ (S Γ X : Type) [TopologicalSpace S] [Group Γ] [TopologicalSpace Γ]
      [DiscreteTopology Γ] [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
      [MulAction Γ X] [ContinuousConstSMul Γ X] [ProperlyDiscontinuousSMul Γ X]
      (hfree : ∀ (γ : Γ) (x : X), γ • x = x → γ = 1)
      (projX : X → S) (hprojX : Continuous projX)
      (hproj : ∀ (γ : Γ) (x : X), projX (γ • x) = projX x)
      (Q : Type) [TopologicalSpace Q] (q : X → Q) (projQ : Q → S),
      IsSQuotient (constSGroup S Γ) projX (constSAction S Γ X projX hproj) Q q projQ →
      (∀ (γ : C(unitInterval, Q)) (x₀ : X), q x₀ = γ 0 →
        ∃ γtilde : C(unitInterval, X), q ∘ γtilde = γ ∧ γtilde 0 = x₀) ∧
      (∀ (A : Type) [TopologicalSpace A] (H : C(unitInterval × A, Q)) (f : C(A, X)),
        (∀ a : A, q (f a) = H (0, a)) →
        ∃ Htilde : C(unitInterval × A, X),
          (∀ p : unitInterval × A, q (Htilde p) = H p) ∧
          (∀ a : A, Htilde (0, a) = f a))) := by
  sorry

end OMA.S_mo_446351
