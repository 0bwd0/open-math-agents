import Mathlib

/-! # Action of finite group vs action of the associated constant group scheme
https://mathoverflow.net/questions/388698
-/
namespace OMA.S_mo_388698
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
universe u

/-- Use the disjoint-union presentation of `G_S ×_S X`: its summand at `g` is `X`.
The unit law is tested on `X`, and associativity on the `(g,h)` summands of
`G_S ×_S G_S ×_S X`. The action itself is a single morphism over `S`. -/
def SchemeAction (G : Type u) [Group G] {S : Scheme.{u}} (X : Over S) :=
  {a : (∐ fun _ : G => X) ⟶ X //
    Limits.Sigma.ι (fun _ : G => X) 1 ≫ a = 𝟙 X ∧
    ∀ g h : G, Limits.Sigma.ι (fun _ : G => X) (g*h) ≫ a =
      (Limits.Sigma.ι (fun _ : G => X) h ≫ a) ≫ (Limits.Sigma.ι (fun _ : G => X) g ≫ a)}

theorem main : ∀ {S : Scheme.{u}} {G : Type u} [Group G] [Finite G] (X : Over S),
    ∃ e : (G →* Aut X) ≃ SchemeAction G X, ∀ ρ g,
      Limits.Sigma.ι (fun _ : G => X) g ≫ (e ρ).1 = (ρ g).hom := by sorry
end OMA.S_mo_388698
