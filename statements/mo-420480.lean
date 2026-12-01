import Mathlib
/-! # Can we define partial group actions on (finite) sets via generators and relators?
https://mathoverflow.net/questions/420480

Finite-query reduction of the uniform word problem to the generated-extension test.
Adjoin one generator naming the input word. Try the finitely many assignments of
empty or identity maps on two states, requiring the new generator to be empty.
-/
namespace OMA.S_mo_420480
abbrev G {Y : Type*} (R : List (FreeGroup Y)) := PresentedGroup {r | r ∈ R}
def enlarged {Y : Type*} (R : List (FreeGroup Y)) (w : FreeGroup Y) : List (FreeGroup (Option Y)) :=
  (FreeGroup.of none * (FreeGroup.map some w)⁻¹) :: R.map (FreeGroup.map some)

def PartialBij {X : Type*} (f : X → X → Prop) : Prop :=
  (∀ x y z, f x y → f x z → y = z) ∧ (∀ x y z, f y x → f z x → y = z)
inductive Path {Y X H : Type*} [Group H] (a : Y → H) (e : Y → X → X → Prop) : H → X → X → Prop
  | nil (x) : Path a e 1 x x
  | pos {g x y z} (i) : Path a e g x y → e i y z → Path a e (a i * g) x z
  | neg {g x y z} (i) : Path a e g x y → e i z y → Path a e ((a i)⁻¹ * g) x z

def Extends {Y X H : Type*} [Group H] (a : Y → H) (e : Y → X → X → Prop) : Prop :=
  ∃ p : H → X → X → Prop, (∀ g, PartialBij (p g)) ∧
    (∀ x y, p 1 x y ↔ x = y) ∧ (∀ g x y, p g⁻¹ x y ↔ p g y x) ∧
    (∀ g h x y z, p h x y → p g y z → p (g*h) x z) ∧
    (∀ i x y, p (a i) x y ↔ e i x y) ∧ (∀ g x y, p g x y ↔ Path a e g x y)

def testEdge {Y : Type*} (b : Option Y → Bool) (i : Option Y) (x y : Fin 2) : Prop :=
  b i = true ∧ x = y

theorem main : ∀ {Y : Type} [Fintype Y] [DecidableEq Y] (R : List (FreeGroup Y)) (w : FreeGroup Y),
    PresentedGroup.mk {r | r ∈ R} w ≠ 1 ↔
      ∃ b : Option Y → Bool, b none = false ∧ Extends
        (PresentedGroup.of : Option Y → G (enlarged R w)) (testEdge b) := by sorry
end OMA.S_mo_420480
