import Mathlib
/-! # Which groups have undetectable third U(1)-cohomology?
https://mathoverflow.net/questions/378205

An additional example is the elementary abelian group of order 125. We use
additive notation for both the group and U(1) = ℝ/ℤ, and inhomogeneous cochains
with trivial coefficient action. A nonzero class restricting to zero on every
proper subgroup lies in the kernel for every proposed detector.
-/
namespace OMA.S_mo_378205
abbrev G := Fin 3 → ZMod 5

def Cocycle {A : Type*} [AddGroup A] (f : A → A → A → UnitAddCircle) : Prop :=
  ∀ w x y z, f x y z - f (w+x) y z + f w (x+y) z - f w x (y+z) + f w x y = 0

def Boundary {A : Type*} [AddGroup A] (f : A → A → A → UnitAddCircle) : Prop :=
  ∃ b : A → A → UnitAddCircle, ∀ x y z, f x y z = b y z - b (x+y) z + b x (y+z) - b x y

theorem main : ∃ f : G → G → G → UnitAddCircle, Cocycle f ∧ ¬ Boundary f ∧
    ∀ S : AddSubgroup G, S ≠ ⊤ → Boundary (fun (x y z : S) => f x y z) := by sorry
end OMA.S_mo_378205
