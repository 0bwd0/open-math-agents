import OMAStatements.S_mo_492863
import Mathlib
open CategoryTheory OMA.S_mo_492863
universe u
namespace StrictProof
variable {G : Type u} [Group G]
abbrev R (G : Type u) [Group G] := Action.ofMulAction G G
def orbit {X : Action (Type u) G} (x : X.V) : R G ⟶ X :=
  ⟨TypeCat.ofHom (fun g : G => (X.ρ g) x), by
    intro g
    apply ConcreteCategory.hom_ext
    intro k
    let h : G := k
    change (X.ρ (g * h)) x = (X.ρ g) ((X.ρ h) x)
    rw [map_mul]; rfl⟩
lemma atOne {X : Action (Type u) G} (x : X.V) : (orbit x).hom (1 : G) = x := by
  change (X.ρ 1) x = x
  rw [map_one]; rfl
lemma eqorb {X Y T : Action (Type u) G} (f : X ⟶ Y) (t : T ⟶ Y) (x : X.V) (v : T.V) (h : f.hom x = t.hom v) : orbit x ≫ f = orbit v ≫ t := by
  apply Action.Hom.ext
  apply ConcreteCategory.hom_ext
  intro g
  let k : G := g
  change f.hom ((X.ρ k) x) = t.hom ((T.ρ k) v)
  exact (ConcreteCategory.congr_hom (f.comm k) x).trans ((congrArg (fun w => (Y.ρ k) w) h).trans (ConcreteCategory.congr_hom (t.comm k) v).symm)
lemma diff {X Y : Action (Type u) G} {a b : X ⟶ Y} (h : a ≠ b) : ∃ x : X.V, a.hom x ≠ b.hom x := by
  by_contra! hh
  exact h (Action.Hom.ext (ConcreteCategory.hom_ext _ _ hh))
end StrictProof
open StrictProof
theorem OMA.solution : type_of% @OMA.S_mo_492863.main := by
  intro G _ X Y f
  constructor
  · intro H y
    let D := Action.trivial G (G → Bool)
    let c (b : Bool) : R G ⟶ D := ⟨TypeCat.ofHom (fun _ _ => b), by intro g; rfl⟩
    have hc : c false ≠ c true := by
      intro he
      have hh := ConcreteCategory.congr_hom (congrArg Action.Hom.hom he) (1 : G)
      exact Bool.noConfusion (congrFun hh (1 : G))
    obtain ⟨S,p,i,j,hi,hj,hn⟩ := H (R G) (orbit y) D _ _ hc
    obtain ⟨s,hs⟩ := diff hn
    let k : G := p.hom s
    have liftEq (l : S ⟶ X) (hl : l ≫ f = p ≫ orbit y) : f.hom ((X.ρ k⁻¹) (l.hom s)) = y := by
      have hh : f.hom (l.hom s) = (Y.ρ k) y := ConcreteCategory.congr_hom (congrArg Action.Hom.hom hl) s
      calc
        _ = (Y.ρ k⁻¹) (f.hom (l.hom s)) := ConcreteCategory.congr_hom (f.comm _) _
        _ = (Y.ρ k⁻¹) ((Y.ρ k) y) := congrArg _ hh
        _ = (Y.ρ (k⁻¹ * k)) y := by rw [map_mul]; rfl
        _ = y := by rw [inv_mul_cancel, map_one]; rfl
    refine ⟨_,_,liftEq i hi,liftEq j hj,?_⟩
    intro he
    apply hs
    have recov (v : X.V) : (X.ρ k) ((X.ρ k⁻¹) v) = v := by
      change ((X.ρ k * X.ρ k⁻¹)) v = v
      rw [← map_mul, mul_inv_cancel, map_one]; rfl
    exact (recov _).symm.trans ((congrArg (fun w => (X.ρ k) w) he).trans (recov _))
  · intro H T t D a b hab
    obtain ⟨v,_⟩ := diff hab
    obtain ⟨x,z,hx,hz,hne⟩ := H (t.hom v)
    refine ⟨R G,orbit v,orbit x,orbit z,eqorb _ _ _ _ hx,eqorb _ _ _ _ hz,?_⟩
    intro he
    exact hne ((atOne x).symm.trans ((ConcreteCategory.congr_hom (congrArg Action.Hom.hom he) (1 : G)).trans (atOne z)))
