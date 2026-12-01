import Mathlib

/-! # When does min_x max_y f(x,y) = min_y max_x f(x,y) hold?
https://mathoverflow.net/questions/355607

Two independent structural conditions. Besides symmetry on a common space,
joint invariance under a group transitive on each strategy space suffices even
for unrelated strategy spaces. A single attained global maximum then propagates
to every row and column, giving attainment of both minimax values.
-/
namespace OMA.S_mo_355607

def MinMax {X Y : Type*} (f : X → Y → ℝ) (t : ℝ) : Prop :=
  ∃ m : X → ℝ, (∀ x, IsGreatest (Set.range (f x)) (m x)) ∧ IsLeast (Set.range m) t

theorem main :
    (∀ (X : Type*) [Nonempty X] (f : X → X → ℝ), (∀ x y, f x y = f y x) →
      (∀ t, MinMax f t → MinMax (fun y x => f x y) t) ∧
      ((⨅ x, ⨆ y, (f x y : EReal)) = (⨅ y, ⨆ x, (f x y : EReal)))) ∧
    (∀ (G X Y : Type*) [Group G] [Nonempty X] [Nonempty Y] [MulAction G X] [MulAction G Y]
      [MulAction.IsPretransitive G X] [MulAction.IsPretransitive G Y] (f : X → Y → ℝ),
      (∀ (g : G) x y, f (g • x) (g • y) = f x y) →
      ∀ u v, (∀ x y, f x y ≤ f u v) →
        MinMax f (f u v) ∧ MinMax (fun y x => f x y) (f u v)) := by
  sorry

end OMA.S_mo_355607
