import Mathlib

/-! # Pullback of a constant sheaf over arbitrary sites
https://mathoverflow.net/questions/294535

We use the intrinsic description of the constant sheaf on a set as the coproduct
of copies of the terminal sheaf indexed by that set.
-/
namespace OMA.S_mo_294535
open CategoryTheory Limits
universe u

theorem main : ∀ {C D : Type u} [Category.{u} C] [Category.{u} D]
    (J : GrothendieckTopology C) (K : GrothendieckTopology D)
    (F : Sheaf J (Type u) ⥤ Sheaf K (Type u)) [F.IsLeftAdjoint] [PreservesFiniteLimits F]
    (S : Type u) [HasColimitsOfShape (Discrete S) (Sheaf J (Type u))]
    [HasColimitsOfShape (Discrete S) (Sheaf K (Type u))],
    Nonempty (F.obj (∐ fun _ : S => ⊤_ (Sheaf J (Type u))) ≅
      ∐ fun _ : S => ⊤_ (Sheaf K (Type u))) := by sorry
end OMA.S_mo_294535
