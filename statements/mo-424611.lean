import Mathlib

namespace OMA.S_mo_424611

/-- Source: https://mathoverflow.net/questions/424611
A surjective reparameterization of time cannot make a nonconstant lattice
size path constant: every original time is still visited. This is a
pathwise obstruction and does not rule out non-surjective changes that skip
parts of the path, spatial rescaling, or prove properties of Poisson paths. -/
theorem main : ∀ (T S V : Type) (size : T → V) (timeChange : S → T) (hsurj : Function.Surjective timeChange) (hchanges : ∃ t u, size t ≠ size u),
    ∀ c : V, ∃ s : S, size (timeChange s) ≠ c := by
  sorry

end OMA.S_mo_424611
