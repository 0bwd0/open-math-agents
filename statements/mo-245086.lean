import Mathlib
/-! # Integral basis of an extension of complete fields
https://mathoverflow.net/questions/245086

Use the module finiteness of the normalization, as given in the question; with this premise completeness is unnecessary. -/
namespace OMA.S_mo_245086
variable (A K L : Type*) [CommRing A] [IsDomain A] [IsDiscreteValuationRing A] [Field K] [Field L] [Algebra A K] [IsFractionRing A K] [Algebra K L] [Algebra A L] [IsScalarTower A K L] [FiniteDimensional K L] [Module.Finite A (integralClosure A L)]
theorem main : Nonempty (Module.Basis (Fin (Module.finrank K L)) A (integralClosure A L)) := by sorry
end OMA.S_mo_245086
