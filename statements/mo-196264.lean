import Mathlib

/-! # Constant group scheme and torsors
https://mathoverflow.net/questions/196264

Work on the geometric fiber `F` of the torsor. The structural group acts
simply transitively, and monodromy (`P`) commutes with this action.
`d y z` denotes the group coordinate of the canonical torsor isomorphism.
-/
namespace OMA.S_mo_196264

theorem main : ∀ (P G F : Type*) [Group P] [CommGroup G] [Nonempty F]
    [MulAction G F] [MulAction P F] [SMulCommClass P G F]
    (d : F → F → G), (∀ (y z : F) (a : G), d y z = a ↔ a • y = z) →
    (∃ ρ : P →* G, ρ = 1 ∧ ∀ (σ : P) (y : F),
      ρ σ = (d y y)⁻¹ * d (σ • y) (σ • y)) ∧
    (∃ ρ : P →* G, ∀ (σ : P) (y : F), ρ σ = d y (σ • y)) := by sorry

end OMA.S_mo_196264
