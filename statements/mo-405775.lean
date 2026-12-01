import Mathlib

/-! # Are weighted limits terminal in a category of cones?
https://mathoverflow.net/questions/405775

Test the proposed characterization in the cartesian Bénabou cosmos given by the
three-element complete Heyting chain. Tensor is minimum and the unit is top.
For a discrete enriched index, a diagram and a weight are just families.
-/
namespace OMA.S_mo_405775

abbrev V := Fin 3

structure VCat (X : Type) where
  hom : X → X → V
  ident : ∀ x, hom x x = 2
  comp : ∀ x y z, min (hom x y) (hom y z) ≤ hom x z

/-- A point of the weighted cone object: all the legs exist. There is no
further leg data in a posetal cosmos. -/
def ConeAt {X I : Type} (C : VCat X) (W : I → V) (D : I → X) (t : X) : Prop :=
  ∀ i, W i ≤ C.hom t (D i)

/-- In the pullback cone category (tip maps oriented towards the limit), all
tip arrows are compatible by thinness. The hom object between two cones is
thus the hom of their tips: the hom between their cone points in the slice
imposes no further bound. Enriched terminality requires these homs to be top. -/
def TerminalCone {X I : Type} (C : VCat X) (W : I → V) (D : I → X) (l : X) : Prop :=
  ConeAt C W D l ∧ ∀ t, ConeAt C W D t → C.hom t l = 2

/-- Equality of C(t,l) with the end of the internal homs [W i,C(t,D i)],
expressed by its lower bounds and the tensor/internal-hom adjunction. In a
poset these objectwise equalities are automatically enriched natural. -/
def Represents {X I : Type} (C : VCat X) (W : I → V) (D : I → X) (l : X) : Prop :=
  ∀ t r, r ≤ C.hom t l ↔ ∀ i, min r (W i) ≤ C.hom t (D i)

theorem main : ∀ (X I : Type) (C : VCat X) (W : I → V) (D : I → X) (l : X),
    TerminalCone C W D l ↔ Represents C W D l := by sorry
end OMA.S_mo_405775
