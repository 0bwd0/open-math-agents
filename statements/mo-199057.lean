import Mathlib

/-! # Local rings with finite type maximal ideal
https://mathoverflow.net/questions/199057
-/
namespace OMA.S_mo_199057

theorem main : ∀ (A : Type*) [CommRing A] [IsLocalRing A],
    let m := IsLocalRing.maximalIdeal A
    m.FG → ¬ m.IsPrincipal → IsNoetherianRing (AdicCompletion m A) →
    Module.FaithfullyFlat A (AdicCompletion m A) → IsNoetherianRing A := by sorry

end OMA.S_mo_199057
