import Mathlib

/-! # When is a right lifting property closed under pushouts?
https://mathoverflow.net/questions/397550

In unpointed topological spaces the binary coproduct is the topological sum.
We use the question's convention that the fixed map is the right arrow.
-/
namespace OMA.S_mo_397550
universe u

/-- The right lifting property of `f` against `C → ⊤`, written pointwise:
the lower edge picks `y`, the upper edge is `a`, and the diagonal picks `x`. -/
def Lifts {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (T : Type u) [TopologicalSpace T] : Prop :=
  ∀ (a : C(T, X)) (y : Y), (∀ t, f (a t) = y) →
    ∃ x : X, f x = y ∧ ∀ t, a t = x

def Good {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) : Prop :=
  ∀ (C D : Type u) [TopologicalSpace C] [TopologicalSpace D],
    Lifts f C → Lifts f D → Lifts f (C ⊕ D)

theorem main : ∀ {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)), Good f ↔ Function.Injective f := by sorry
end OMA.S_mo_397550
