import Mathlib
/-! # Coim factorization of a morphism in a complete well-powered category
Source: https://mathoverflow.net/questions/142923

In the pointed setting the coimage projection is the cokernel of the kernel.
-/
namespace OMA.S_mo_142923
open CategoryTheory Limits
theorem main : ∀ (C : Type 1) [Category.{0} C] [HasLimits C] [HasColimits C]
    [WellPowered.{0} C] [HasZeroObject C] [HasZeroMorphisms C]
    {X Y : C} (f : X ⟶ Y), Mono (cokernel.desc (kernel.ι f) f (kernel.condition f)) := by sorry
end OMA.S_mo_142923
