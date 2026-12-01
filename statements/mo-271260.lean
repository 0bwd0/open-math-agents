import Mathlib

/-! # Contracted product of torsors
https://mathoverflow.net/questions/271260 -/
namespace OMA.S_mo_271260

inductive Balance (G X Y : Type*) [Group G] [MulAction G X] [MulAction G Y] : X × Y → X × Y → Prop where
  | move (g : G) (x : X) (y : Y) : Balance G X Y (g • x, y) (x, g • y)

abbrev Torsor (G X : Type*) [Group G] [MulAction G X] := Nonempty X ∧ ∀ x y : X, ∃! g : G, g • x = y

theorem main : ∀ (G X Y : Type*) [Group G] [MulAction G X] [MulAction G Y],
  Torsor G X → Torsor G Y → (∃ a b : G, a*b ≠ b*a) →
  ¬ ∃ A : MulAction G (Quot (Balance G X Y)),
    @Torsor G _ _ A ∧ ∀ (g : G) (x : X) (y : Y),
      g • Quot.mk (Balance G X Y) (x,y) = Quot.mk _ (g • x,y) := by sorry
end OMA.S_mo_271260